-- Prove2me | Theorems.hex_8d.hex_61.Thm_SmoothedPlanted_FFK_lifted_update_trace
-- name    : SmoothedPlanted.FFK.lifted_update_trace
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-19T04:37:20.660961+00:00
-- url     : https://prove2.me/theorems/8d617989-833c-5c0a-af5d-588fcebb3f3e
-- title:
--   Polynomial-time implementation of bounded updates for the lifted SDP
-- statement:
--   For fixed alphabet size q, implement on TM2 a bounded run of additive updates of the literal block, starting from zero and maintaining the affine Gram constraints. Keep a weakly feasible candidate at least as good as every iterate taking an objective step, and return its shifted threshold bits. Each update follows either the mass gradient or the gradient of a constraint with slack at most −ε/2. These constraints are literal nonnegativity, the two sum budgets, the variable caps and PSD quadratic forms. The gradient identity is required on the affine space only. Entries of the direction are bounded by four. The step size and polynomial number of steps are explicit in the statement. Only the bits are output. No comparison with an optimal matrix is assumed.
-- source:
--   Derived computational subproblem for SmoothedPlanted.FFK.weak_lifted_threshold. The explicit iteration and bounds are specific to this reduction.

import Definitions.hex_17.hex_08.Def_SmoothedPlanted_FFK_SuccessEvent
import Definitions.hex_a6.hex_8c.Def_SmoothedPlanted_FFK_Incompatibility

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SmoothedPlanted.FFK

open Classical Matrix in
theorem lifted_update_trace (q : ℕ) (hq : 1 ≤ q) :
    ∃ alg : RecoveryInput q → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput id alg) ∧
      (∀ x, (alg x).length = x.n) ∧
      (∀ x, x.k = 1 → outputSet x.n (alg x) = ∅) ∧
      ∀ x : RecoveryInput q, 2 ≤ x.k → x.k ≤ x.n →
        let I := Fin x.n × Fin q
        let G := incompatibility x.labels
        let B := (x.budget : ℝ) + 1
        let d := x.n*q
        let R := 5 + 2 * ((x.n : ℝ) * q)^2 + 2 * q
        let ε := (2 * ((x.n : ℝ) + 1) * R)⁻¹
        let H := 16 * (d+1)^2
        let L := 4 * (x.n+1) * (5 + 2*d^2 + 2*q)
        let N := (d^2 * (x.n^2+1)^2 + 1) * H * L^2
        let α := ((H:ℝ) * L)⁻¹
        let affine := fun Z : Gram I => Z.IsSymm ∧ Z none none = 1 ∧
          ∀ v, Z none (some v) = Z (some v) (some v)
        let off := fun Z : Gram I => ∑ i, ∑ j, if i ≠ j then Z (some i) (some j) else 0
        let edge := fun Z : Gram I => (∑ i, ∑ j, if G.Adj i j then Z (some i) (some j) else 0) / 2
        ∃ (X : ℕ → Gram I) (b : ℕ), b ≤ N ∧
          (∀ i j, X 0 (some i) (some j) = 0) ∧ (∀ t, affine (X t)) ∧
          (X b + ε • (1 : Gram I)).PosSemidef ∧
          (∀ i j, -ε ≤ X b (some i) (some j)) ∧
          off (X b) ≤ (x.k : ℝ) * (x.k - 1 : ℝ) + ε ∧
          edge (X b) ≤ B + ε ∧ (∀ i, variableMass (X b) i ≤ 1 + ε) ∧
          (∀ i, i ∈ outputSet x.n (alg x) ↔
            1 + R * ε ≤ 2 * (variableMass (X b) i + q * (2 * ε))) ∧
          ∀ t < N, ∃ D : Matrix I I ℝ, (∀ i j, |D i j| ≤ 4) ∧
            (∀ i j, X (t+1) (some i) (some j) = X t (some i) (some j) + α * D i j) ∧
            let step := fun (f : Gram I → ℝ) =>
              ∀ Z : Gram I, affine Z → f Z - f (X t) =
                ∑ i, ∑ j, D i j * (Z (some i) (some j) - X t (some i) (some j))
            let cut := fun (f : Gram I → ℝ) => f (X t) ≤ -ε/2 ∧ step f
            (mass (X t) ≤ mass (X b) ∧ step mass) ∨
            (∃ i j, cut (fun Z => Z (some i) (some j))) ∨
            cut (fun Z => (x.k : ℝ) * (x.k - 1 : ℝ) - off Z) ∨
            cut (fun Z => B - edge Z) ∨
            (∃ i, cut (fun Z => 1 - variableMass Z i)) ∨
            (∃ z : Option I → ℝ, cut (fun Z => z ⬝ᵥ (Z *ᵥ z))) := by sorry

end SmoothedPlanted.FFK
