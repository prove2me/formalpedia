-- Prove2me | Theorems.hex_99.hex_e1.Thm_FermiLindbladLearn_lemma_C_3
-- name    : FermiLindbladLearn.lemma_C_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:39.247886+00:00
-- url     : https://prove2.me/theorems/99e16715-e7eb-5561-a895-5a1320ed3436
-- title:
--   Lemma C.3 — spatially truncated inversion: $\|\hat h-h\|_\infty,\|\hat G-G\|_\infty\le B_{k,R}(\varepsilon_L+\bar\alpha e^{-\mu L}+\bar\alpha e^{-\mu R})$
-- statement:
--   There is $C_k\ge1$ (the constant of $B_{k,R}=C_k\sum_{t=0}^{k-1}\binom{V(R)}{t}3^t$) such that, under Definition 6.8 and Assumption C.1 at scales $R,L$, if every required derivative ($s_{ij}(S)$ and $\Lambda^{S|1}_{C,D}$ for every region $S$ with $|S|\le k$, $\mathrm{diam}_G(S)\le R$) is estimated to error at most $\varepsilon_L$, the procedure that calibrates (62), applies (30) and the recursion (36) only to coefficients and diagonal extensions of support diameter at most $R$, and sets all other physical coordinates to zero, returns $\|\hat h-h\|_\infty,\|\hat G-G\|_\infty\le B_{k,R}(\varepsilon_L+\bar\alpha e^{-\mu L}+\bar\alpha e^{-\mu R})$ (108); the corrected-derivative query list and the classical recursion have size $\mathcal O_k(n_{k,R})$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: the procedure (calibration, restricted transform, truncated recursion) → `truncInvert G k R`, with the calibration of marker 1 and $\hat b_1$ from (57); the marker Majoranas are arbitrary (quantified); reason: one marker suffices for the dressing; the procedure is the paper's
--   - reading: the query list and the recursion have size $\mathcal O_k(n_{k,R})$ → $\sum_S(16^{|S|}+3)\le C_kn_{k,R}$ over the regions $S$, and the number of indices $(A,B)$ with support diameter at most $R$ is $\le C_kn_{k,R}$; reason: the queries are $\Lambda^{S|1}_{C,D}$ ($C,D\subseteq\mathcal M(S)$) and three $s_{ij}$ per region; the recursion nodes are the indices of support diameter at most $R$
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma C.3, p. 39

import Mathlib
import Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace FermiLindbladLearn

/-- Lemma C.3 (Spatially truncated inversion), arXiv:2610.00448v1, p. 39. There is `C_k ≥ 1`
(the constant of `B_{k,R} = C_k Σ_{t=0}^{k−1} binom(V(R), t) 3^t`, (107)) such that, under
Definition 6.8 (parameters `ᾱ, μ`) and Assumption C.1 at scales `R, L`, if every required
derivative (`s_ij(S)` and `Λ^{S|1}_{C,D}` for every region `S` with `|S| ≤ k`, `diam_G(S) ≤ R`) is
estimated to error at most `ε_L`, then the procedure that calibrates (62), applies the restricted
transform (30) and the recursion (36) only to coefficients and diagonal extensions of support
diameter at most `R`, and sets all other physical coordinates to zero, returns arrays with
`‖ĥ − h‖_∞, ‖Ĝ − G‖_∞ ≤ B_{k,R}(ε_L + ᾱe^{−μL} + ᾱe^{−μR})` (108); and the corrected-derivative
query list and the classical recursion have size `𝒪_k(n_{k,R})`. -/
theorem lemma_C_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ Ck : ℝ, 1 ≤ Ck ∧ ∀ {m : ℕ} (G : SimpleGraph (Fin m)) (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (X : Finset (Fin m) → Fin 3 → Fin m) (K : ℕ) (col : Finset (Fin m) → Fin K),
      AssumptionC1 G k R L X K col →
      ∀ a : Finset (Fin m) → Fin 3 → Fin (2 * m), (∀ S, IsRegion G k R S → ∀ i, modeOf (a S i) = X S i) →
      ∀ (D : Decomp m), IsWitness k D → ∀ abar μ : ℝ, 0 < abar → 0 < μ → ExpTail G D abar μ →
      ∀ (εL : ℝ), 0 ≤ εL → ∀ est : DerivEst m,
        (∀ S, IsRegion G k R S →
          (∀ i j : Fin 3, i < j → ‖est.1 S i j - sPair (gen D) (a S i) (a S j)‖ ≤ εL) ∧
          ∀ C ⊆ Mset S, ∀ D' ⊆ Mset S, ‖est.2 S C D' - LamInt (gen D) (a S 0) C D'‖ ≤ εL) →
        CoeffClose k (BkR Ck G k R * (εL + abar * Real.exp (-μ * L) + abar * Real.exp (-μ * R)))
          (truncInvert G k R est) (coeffs (gen D)) ∧
        (((Finset.univ.filter (fun S : Finset (Fin m) => IsRegion G k R S)).sum
            (fun S => (4 ^ S.card) ^ 2 + 3) : ℕ) : ℝ) ≤ Ck * nkR G k R ∧
        ((((chiIdx m k).filter (fun p => DiamLE G (suppF2 p.1 p.2) R)).card : ℕ) : ℝ) ≤
          Ck * nkR G k R := by sorry

end FermiLindbladLearn
