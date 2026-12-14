-- Prove2me | Theorems.hex_82.hex_a2.Thm_GeneralQPA_theorem_S4_9
-- name    : GeneralQPA.theorem_S4_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:43.672144+00:00
-- url     : https://prove2.me/theorems/82a27070-686d-5cc0-8bdf-2b5644130950
-- title:
--   Theorem S4.9 — uniform $1/n$ expansion of finite products of shifted gap factors
-- statement:
--   Fix $s>1$, a degree $q$, an order $\iota$, $\eta$ factors and $\epsilon>0$. Let $\Delta_i=n\bar\Delta_i\in\mathbb N$ with $\bar\Delta_i\ge\epsilon$, signs $\sigma_i\in\{\pm1\}$, bounded shifts $c_i=O_d(1)$ and functions $P_i(t)=O((1+\|t\|_1)^q)$ of the edge variables $t$. Set $Q_{i,0}=1$ and $Q_{i,r}=\sigma_i(-c_i)^{r-1}\bar\Delta_i^{-r}P_i$ for $r\ge1$, and $f^{(j)}=\sum_{r_1+\dots+r_\eta=j}\prod_iQ_{i,r_i}$. Then
--
--   $$f_n(t)=\prod_{i=1}^{\eta}\Big(1+\sigma_i\frac{P_i(t)}{\Delta_i+c_i}\Big)=\sum_{j=0}^{\iota}n^{-j}f^{(j)}(t)+O^{(n)}_{d,\epsilon,\eta}\big(n^{-(\iota+1)}s^{\|t\|_1}\big),$$
--
--   with $f^{(0)}=1$, $f^{(1)}=\sum_i\sigma_iP_i/\bar\Delta_i$ and $f^{(j)}=O_{d,\epsilon,\eta}(s^{\|t\|_1})$, all uniformly over $t$ and the normalized gaps.
--
--   The theorem produces the first-order expansions of all utility components.
--
--   Differences from the source:
--   - generalization: polynomials P_i with P_i(t) = O((1 + ‖t‖₁)^q) → arbitrary functions with |P_i(t)| ≤ C_P (1 + ‖t‖₁)^q; reason: the proof uses only this growth bound; polynomials are a special case
--   - reading: shifts c_i = O_d(1) → uniformly over shifts with |c_i| ≤ C_c; reason: the stated uniformity
--   - reading: 'there are coefficient functions … explicitly (S126)' → the expansion is asserted with the explicit coefficients of Eq. (S126); reason: the theorem identifies the coefficients
--   - encoding: t ∈ Z^{d(d−1)/2}_{≥0} → t : Edge d → ℕ; reason: the edge variables of Definition S4.2
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S4.9, p. 23 (PDF 39)

import Mathlib
import Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S4.9 (Uniform expansion bounds for finite products), PDF 39–40. Fix `s > 1`, a degree
`q`, an order `ι`, `η` factors, `ϵ > 0`, signs `σ_i = ±1`, shifts `|c_i| ≤ C_c` and functions
`P_i` with `|P_i(t)| ≤ C_P (1 + ‖t‖₁)^q`. For `∆_i = n ∆̄_i ∈ ℕ` with `∆̄_i ≥ ϵ`,
`f_n(t) = Π_i (1 + σ_i P_i(t)/(∆_i + c_i)) = Σ_{j=0}^{ι} n^{−j} f^{(j)}(t) + O^{(n)}(n^{−(ι+1)} s^{‖t‖₁})`
(Eq. (S124)) with `f^{(j)} = Σ_{r_1+⋯+r_η=j} Π_i Q_{i,r_i}`, `Q_{i,0} = 1`,
`Q_{i,r} = σ_i (−c_i)^{r−1} ∆̄_i^{−r} P_i` (Eqs. (S125)–(S126)); `f^{(0)} = 1`,
`f^{(1)} = Σ_i σ_i P_i/∆̄_i`, and `f^{(j)} = O(s^{‖t‖₁})`, uniformly in `t` and the gaps. -/
theorem theorem_S4_9 {d : ℕ} (s : ℝ) (hs : 1 < s) (qdeg ι η : ℕ) (ϵ : ℝ) (hϵ : 0 < ϵ)
    (σ : Fin η → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (Cc : ℝ)
    (P : Fin η → (Edge d → ℕ) → ℝ) (CP : ℝ)
    (hP : ∀ i t, |P i t| ≤ CP * (1 + (tNorm t : ℝ)) ^ qdeg) :
    let Q : (Fin η → ℝ) → (Fin η → ℝ) → Fin η → ℕ → (Edge d → ℕ) → ℝ :=
      fun Δbar c i r t => if r = 0 then 1 else σ i * (-c i) ^ (r - 1) / Δbar i ^ r * P i t
    let coeff : (Fin η → ℝ) → (Fin η → ℝ) → ℕ → (Edge d → ℕ) → ℝ :=
      fun Δbar c j t => ∑ rr ∈ (Fintype.piFinset fun _ : Fin η => Finset.range (j + 1)).filter
        (fun rr => ∑ i, rr i = j), ∏ i, Q Δbar c i (rr i) t
    (∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ Δbar c : Fin η → ℝ, (∀ i, ϵ ≤ Δbar i) →
      (∀ i, ∃ z : ℕ, (z : ℝ) = n * Δbar i) → (∀ i, |c i| ≤ Cc) → ∀ t,
        |∏ i, (1 + σ i * P i t / (n * Δbar i + c i)) -
            ∑ j ∈ Finset.range (ι + 1), coeff Δbar c j t / (n : ℝ) ^ j| ≤
          K * s ^ tNorm t / (n : ℝ) ^ (ι + 1)) ∧
    (∀ Δbar c t, coeff Δbar c 0 t = 1) ∧
    (∀ Δbar c t, coeff Δbar c 1 t = ∑ i, σ i * P i t / Δbar i) ∧
    (∃ K : ℝ, ∀ Δbar c : Fin η → ℝ, (∀ i, ϵ ≤ Δbar i) → (∀ i, |c i| ≤ Cc) →
      ∀ j ≤ ι, ∀ t, |coeff Δbar c j t| ≤ K * s ^ tNorm t) := by sorry

end GeneralQPA
