-- Prove2me | Theorems.hex_70.hex_af.Thm_SmoothedPlanted_FFK_weak_lifted_threshold
-- name    : SmoothedPlanted.FFK.weak_lifted_threshold
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:45:11.449378+00:00
-- url     : https://prove2.me/theorems/70afdc3b-5d94-5adf-ac83-948687efb4f0
-- title:
--   Weak lifted SDP optimization with an adjusted output threshold
-- statement:
--   For fixed q ≥ 1, construct a deterministic polynomial-time TM2 machine returning n bits and the empty set for k=1. For 2 ≤ k ≤ n let B be the encoded budget plus one, R = 5 + 2(nq)² + 2q and ε = 1/(2(n+1)R). The bits must agree with the indicated shifted half-threshold on variable masses of a matrix X. X keeps the affine equalities exactly, may violate each scalar inequality by ε, and X+εI must be positive semidefinite. The objective must be at least that of every exactly feasible point minus 1/2. There is no upper accuracy requirement on the objective. The machine need only return the bits.
-- source:
--   Derived computational subproblem for SmoothedPlanted.FFK.additive_lifted_rounding, from Kothari, Louis, Paul and Raghavendra, Recovering Planted Subgraphs in Smoothed Models. The perturbation tolerance and adjusted threshold are specific to this reduction.

import Definitions.hex_17.hex_08.Def_SmoothedPlanted_FFK_SuccessEvent
import Definitions.hex_a6.hex_8c.Def_SmoothedPlanted_FFK_Incompatibility

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SmoothedPlanted.FFK

open Classical in
theorem weak_lifted_threshold (q : ℕ) (hq : 1 ≤ q) :
    ∃ alg : RecoveryInput q → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput id alg) ∧
      (∀ x, (alg x).length = x.n) ∧
      (∀ x, x.k = 1 → outputSet x.n (alg x) = ∅) ∧
      ∀ x : RecoveryInput q, 2 ≤ x.k → x.k ≤ x.n →
        let G := incompatibility x.labels
        let B := (x.budget : ℝ) + 1
        let R := 5 + 2 * ((x.n : ℝ) * q)^2 + 2 * q
        let ε := (2 * ((x.n : ℝ) + 1) * R)⁻¹
        ∃ X : Gram (Fin x.n × Fin q),
          (X + ε • (1 : Gram (Fin x.n × Fin q))).PosSemidef ∧
          X none none = 1 ∧
          (∀ v, X none (some v) = X (some v) (some v)) ∧
          (∀ v w, -ε ≤ X (some v) (some w)) ∧
          (∑ v, ∑ w, if v ≠ w then X (some v) (some w) else 0) ≤
            (x.k : ℝ) * (x.k - 1 : ℝ) + ε ∧
          (∑ v, ∑ w, if G.Adj v w then X (some v) (some w) else 0) / 2 ≤ B + ε ∧
          (∀ i, variableMass X i ≤ 1 + ε) ∧
          (∀ Y, liftedFeasible G x.k B Y → mass Y ≤ mass X + 1/2) ∧
          (∀ i, i ∈ outputSet x.n (alg x) ↔
            1 + R * ε ≤ 2 * (variableMass X i + q * (2 * ε))) := by sorry

end SmoothedPlanted.FFK
