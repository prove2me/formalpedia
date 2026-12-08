-- Prove2me | Theorems.hex_a6.hex_c8.Thm_FermiLindbladLearn_proposition_A_1
-- name    : FermiLindbladLearn.proposition_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:07.709369+00:00
-- url     : https://prove2.me/theorems/a6c82cdd-b4ee-5189-a898-34e11408f191
-- title:
--   Proposition A.1 — SDP accuracy $\|\hat G-G\|_\infty\le3\varepsilon_\chi+2\varepsilon_{\mathrm{SDP}}$, $\|\hat h-h\|_\infty\le2\varepsilon_\chi+\varepsilon_{\mathrm{SDP}}$, size and polynomial runtime
-- statement:
--   Fix $k\ge1$. (i) For $\mathcal L\in\mathbb L_k$ with coefficients $(h,G)$, estimates with $\|\tilde G-G\|_\infty\le\varepsilon_\chi$ and $\|\mathrm{Re}\,\tilde h-h\|_\infty\le\varepsilon_\chi$, and $0<\varepsilon_{\mathrm{SDP}}\le1$, every feasible point of (97) with objective $t\le\varepsilon_\chi+\varepsilon_{\mathrm{SDP}}$ satisfies $\|\hat G-G\|_\infty\le3\varepsilon_\chi+2\varepsilon_{\mathrm{SDP}}$ and $\|\hat h-h\|_\infty\le2\varepsilon_\chi+\varepsilon_{\mathrm{SDP}}$ (98). (ii) The program has $\mathcal O_k(m^k)$ scalar affine constraints and PSD blocks, each of dimension at most $4^k$. (iii) The method of Appendix A.2 runs in time polynomial in the input size and $\log(1/\varepsilon_{\mathrm{SDP}})$ and returns an exactly feasible point with positive-semidefinite Kossakowski blocks (and objective at most $\varepsilon_\chi+\varepsilon_{\mathrm{SDP}}$).
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: the method runs in time polynomial in the input size and $\log(1/\varepsilon_{\mathrm{SDP}})$ → a Turing machine (`TM2ComputableInPolyTime`) on the fixed binary encoding `encInst` of the rational instance (which contains $\varepsilon_{\mathrm{SDP}}$ and the supplied $\bar\alpha$) returning `encPoint` of a rational point; reason: declared bit model; the paper delegates the machine to [20, Theorem 1.1] and uses $\bar\alpha$ for the trace bounds of A.2
--   - reading: returns an exactly feasible point → returns an exactly feasible rational point with objective at most $\varepsilon_\chi+\varepsilon_{\mathrm{SDP}}$ whenever the data satisfy the hypotheses of (i) for some $\mathcal L\in\mathbb L_k$ with $\alpha\le\bar\alpha$; reason: the objective bound derived in Appendix A.2, p. 35, which (i) needs; brief's declared reading
--   - encoding: $\mathcal O_k(m^k)$ scalar affine constraints and PSD blocks → $2(|h\text{-indices}|+2|G\text{-indices}|)\le Cm^k$ (absolute values split into two inequalities, real and imaginary parts) and $2\cdot\#\{e:1\le|e|\le k\}\le Cm^k$; reason: the constraint and block counts of (97)
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition A.1, p. 33

import Mathlib
import Definitions.hex_dd.hex_f8.Def_FermiLindbladLearn_Cost

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace FermiLindbladLearn

/-- Proposition A.1 (SDP accuracy and computational complexity), arXiv:2610.00448v1, p. 33.
Fix `k ≥ 1`. (i) For `L ∈ L_k` with coefficients `(h, G)`, estimates with `‖G̃ − G‖_∞ ≤ ε_χ`,
`‖Re h̃ − h‖_∞ ≤ ε_χ` and `0 < ε_SDP ≤ 1`, every feasible point of (97) with objective
`t ≤ ε_χ + ε_SDP` satisfies `‖Ĝ − G‖_∞ ≤ 3ε_χ + 2ε_SDP` and `‖ĥ − h‖_∞ ≤ 2ε_χ + ε_SDP` (98).
(ii) The program has `𝒪_k(m^k)` scalar affine constraints and PSD blocks, each of dimension at
most `4^k`. (iii) (Declared bit model.) There is a polynomial-time Turing machine that, on every
rational instance (estimates, the supplied strength bound `ᾱ` used for the trace bounds of A.2,
and `ε_SDP`) satisfying the hypotheses of (i) for some `L ∈ L_k` with `α({L_e}) ≤ ᾱ`, returns an
exactly feasible rational point of (97) with positive-semidefinite Kossakowski blocks and
objective `t ≤ ε_χ + ε_SDP` (the objective bound derived in Appendix A.2, p. 35); its running
time is polynomial in the input size, which contains `log(1/ε_SDP)`. -/
theorem proposition_A_1 (k : ℕ) (hk : 1 ≤ k) :
    (∀ {m : ℕ} (D : Decomp m), IsWitness k D → ∀ (xt : CoeffArray m) (εχ εS : ℝ),
      0 < εS → εS ≤ 1 →
      (∀ p ∈ GIdx m k, ‖xt.2 p.1 p.2 - (coeffs (gen D)).2 p.1 p.2‖ ≤ εχ) →
      (∀ A ∈ hIdx m k, ‖((xt.1 A).re : ℂ) - (coeffs (gen D)).1 A‖ ≤ εχ) →
      ∀ P : SDPPoint m, P.Feasible (candAll k) → sdpObj k (candAll k) xt P ≤ εχ + εS →
        (∀ p ∈ GIdx m k, ‖P.Gmat (candAll k) p.1 p.2 - (coeffs (gen D)).2 p.1 p.2‖ ≤
          3 * εχ + 2 * εS) ∧
        ∀ A ∈ hIdx m k, ‖((P.h A : ℝ) : ℂ) - (coeffs (gen D)).1 A‖ ≤ 2 * εχ + εS) ∧
    (∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      (((hIdx m k).card + 2 * (GIdx m k).card : ℕ) : ℝ) * 2 ≤ C * (m : ℝ) ^ k ∧
      ((2 * (Finset.univ.filter (fun e : Finset (Fin m) => candAll k e)).card : ℕ) : ℝ) ≤
        C * (m : ℝ) ^ k ∧
      ∀ e : Finset (Fin m), candAll k e → ∀ p : ℕ, (Iep e p).card ≤ 4 ^ k) ∧
    ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ d : RatSDPData m,
        d.cand = Finset.univ.filter (fun e => candAll k e) → 0 < d.eps → d.eps ≤ 1 →
        0 < d.abar →
        ∀ (εχ : ℝ) (D : Decomp m), IsWitness k D → StrengthLE D d.abar →
          (∀ p ∈ GIdx m k, ‖d.xt.2 p.1 p.2 - (coeffs (gen D)).2 p.1 p.2‖ ≤ εχ) →
          (∀ A ∈ hIdx m k, ‖((d.xt.1 A).re : ℂ) - (coeffs (gen D)).1 A‖ ≤ εχ) →
          ∃ pt : RatPoint m, f (encInst k d) = encPoint k d.cand pt ∧
            pt.toPoint.Feasible (candAll k) ∧
            sdpObj k (candAll k) d.xt pt.toPoint ≤ εχ + d.eps := by sorry

end FermiLindbladLearn
