-- Prove2me | Theorems.hex_4c.hex_21.Thm_FermiLindbladLearn_lemma_4_7
-- name    : FermiLindbladLearn.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:03.373709+00:00
-- url     : https://prove2.me/theorems/4c21f43a-5060-5844-bc5d-4f5ad65fd931
-- title:
--   Lemma 4.7 — worst-case stability of the recursion: errors $\le C_km^k\varepsilon_L$, and $\le C_km^{k-1}\varepsilon_L$ off the identity
-- statement:
--   Fix $k\ge1$. There is $C_k$ depending only on $k$ such that for every $m\ge1$, every $\mathcal L\in\mathbb L_k$ and every $\varepsilon_L\ge0$: if every restricted coefficient $\chi^{[R]}_{A,B}$ ($R=\mathrm{supp}_f(A,B)$, $\pi(A)=\pi(B)$, $|R|\le k$) used by the descending recursion (36) is known to additive error at most $\varepsilon_L$, the recovered coefficients satisfy (37) $|\hat\chi_{A,B}-\chi_{A,B}|\le C_km^k\varepsilon_L$ for all $\pi(A)=\pi(B)$, $|\mathrm{supp}_f(A,B)|\le k$, and (38) $|\hat\chi_{A,B}-\chi_{A,B}|\le C_km^{k-1}\varepsilon_L$ when moreover $1\le|\mathrm{supp}_f(A,B)|$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: the recursion (36) processed by support size $k,k-1,\dots,0$ → `recover k (fun _ => True) y`, the recursion with fuel $k$; reason: every extension strictly enlarges the support, so fuel $k$ computes (36) exactly
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 4.7, p. 12

import Mathlib
import Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma 4.7 (Worst-case stability), arXiv:2610.00448v1, p. 12. Fix `k ≥ 1`. There is `C_k`
depending only on `k` such that for every `m ≥ 1`, every `L ∈ L_k` and every `ε_L ≥ 0`: if every
restricted coefficient `χ^{[R]}_{A,B}` (`R = supp_f(A,B)`, `π(A) = π(B)`, `|R| ≤ k`) used by the
descending recursion (36) is known to additive error at most `ε_L`, the recovered coefficients
satisfy (37) `max_{π(A)=π(B), |supp_f(A,B)| ≤ k} |χ̂_{A,B} − χ_{A,B}| ≤ C_k m^k ε_L` and, on the
nonidentity coefficients, (38) `max_{π(A)=π(B), 1 ≤ |supp_f(A,B)| ≤ k} |χ̂_{A,B} − χ_{A,B}| ≤
C_k m^{k−1} ε_L`. -/
theorem lemma_4_7 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ D : Decomp m, IsWitness k D →
      ∀ (εL : ℝ), 0 ≤ εL → ∀ y : Lab m → Lab m → ℂ,
        (∀ A B : Lab m, par A = par B → (suppF2 A B).card ≤ k →
          ‖y A B - chiR (Lam (gen D)) (suppF2 A B) A B‖ ≤ εL) →
        (∀ A B : Lab m, par A = par B → (suppF2 A B).card ≤ k →
          ‖recover k (fun _ => True) y A B - chi (gen D) A B‖ ≤ C * (m : ℝ) ^ k * εL) ∧
        (∀ A B : Lab m, par A = par B → 1 ≤ (suppF2 A B).card → (suppF2 A B).card ≤ k →
          ‖recover k (fun _ => True) y A B - chi (gen D) A B‖ ≤ C * (m : ℝ) ^ (k - 1) * εL) := by sorry

end FermiLindbladLearn
