-- Prove2me | Theorems.hex_5c.hex_ed.Thm_DynThreshRD_triangular_array_wlln
-- name    : DynThreshRD.triangular_array_wlln
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:57.745727+00:00
-- url     : https://prove2.me/theorems/5ced8ca4-2767-5a00-86e0-9ef9df095bc0
-- title:
--   Lemma D.5 — weak law of large numbers for a triangular array of random matrices
-- statement:
--   For each n let X_{n,1}, ..., X_{n,n} be i.i.d. random p × q matrices (p, q ≥ 1 fixed), and let N be a measurable function with |A_{ij}| ≤ N(A) for every entry (for instance any norm with this property). If sup_n E N(X_{n,1}) < ∞ and E[N(X_{n,1}) 1{N(X_{n,1}) > εn}] → 0 for every ε > 0, then (1/n) ∑_i X_{n,i} - E[X_{n,1}] →p 0, entrywise.
--
--   Differences from the source:
--   - generalization: ||·|| any norm with |A_{ij}| <= ||A|| → any measurable function N with |A_{ij}| <= N(A); reason: only the domination of the entries is used; norms on a finite-dimensional space are continuous, hence measurable, so they are special cases
--   - encoding: conditions on X_{n,1}; convergence of the matrix (1/n) ∑ X_{n,i} - E[X_{n,1}] → the moment and tail conditions for every X_{n,i} (equivalent by identical distribution; the tail condition as: for all ε, δ > 0, eventually ≤ δ); centering by the average of the E[X_{n,i}] (= E[X_{n,1}]); matrices as arrays Fin p → Fin q → ℝ and entrywise convergence in probability; reason: equivalent for i.i.d. rows; entrywise convergence is convergence in any norm for fixed p, q
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma D.5, p. 67

import Definitions.hex_e1.hex_a2.Def_DynThreshRD_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace DynThreshRD

/-- Lemma D.5, Ghosh and Wager, arXiv:2512.15244v2, p. 67: for each `n`, let
`X_{n,1}, …, X_{n,n}` be i.i.d. `p × q` random matrices (as arrays `Fin p → Fin q → ℝ`), with `sup_n E‖X_{n,1}‖ < ∞` and
`E[‖X_{n,1}‖ 1{‖X_{n,1}‖ > εn}] → 0` for every `ε > 0`, for a function `‖·‖` dominating every
entry; then `(1/n) ∑_i X_{n,i} - E[X_{n,1}] →p 0` (entrywise). -/
theorem triangular_array_wlln (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Fin n → Ω n → (Fin p → Fin q → ℝ))
    (hmeas : ∀ n i, Measurable (X n i))
    (hind : ∀ n, iIndepFun (X n) (μ n))
    (hid : ∀ n (i j : Fin n), IdentDistrib (X n i) (X n j) (μ n) (μ n))
    (N : (Fin p → Fin q → ℝ) → ℝ) (hNm : Measurable N)
    (hdom : ∀ (A : (Fin p → Fin q → ℝ)) a b, |A a b| ≤ N A)
    (hsup : ∃ C : ℝ, ∀ n (i : Fin n), ∫⁻ ω, ENNReal.ofReal (N (X n i ω)) ∂(μ n) ≤ ENNReal.ofReal C)
    (htail : ∀ ε > 0, ∀ δ > 0, ∀ᶠ n in atTop, ∀ i : Fin n,
      ∫⁻ ω in {ω | ε * (n : ℝ) < N (X n i ω)}, ENNReal.ofReal (N (X n i ω)) ∂(μ n) ≤
        ENNReal.ofReal δ) :
    ∀ a b, ConvInProb μ
      (fun n ω => (1 / (n : ℝ)) * ∑ i, (X n i ω a b - ∫ ω', X n i ω' a b ∂(μ n))) 0 := by sorry

end DynThreshRD
