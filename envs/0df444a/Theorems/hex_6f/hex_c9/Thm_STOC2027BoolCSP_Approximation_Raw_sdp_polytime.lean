-- Prove2me | Theorems.hex_6f.hex_c9.Thm_STOC2027BoolCSP_Approximation_Raw_sdp_polytime
-- name    : STOC2027BoolCSP.Approximation.Raw.sdp_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T20:31:03.667876+00:00
-- url     : https://prove2.me/theorems/6fc9cf23-341d-5b2a-b097-21e7bd0fc9c3
-- title:
--   Ellipsoid solver of (32) runs in polynomial time
-- statement:
--   The rational ellipsoid solver of equation (32) runs in polynomial time.
--
--   Fix $k \ge 5$. There is a map $f$ from pairs (raw conjunction instance, rational) to raw rational matrices, computable in polynomial time by a multi-tape Turing machine with respect to the binary encodings of raw data, such that for every normalized instance $\mathcal{C}$ of signed $k$-conjunctions and every rational accuracy $0 < \tau \le 1$,
--   $$f(\mathrm{raw}(\mathcal{C}), \tau) = \mathrm{rows}\big(\mathrm{SDPSolve}(\mathcal{C}, \tau)\big),$$
--   the rows (in the order $e, d_1, \dots, d_n, z_1, \dots, z_M$) of the Gram matrix returned by the central-cut ellipsoid method with exact pivoting and dyadic rounding.
--
--   This is the running-time half of (32): together with the correctness of the solver it gives a polynomial-time algorithm computing a feasible near-optimal solution of the relaxation (5).
--
--   **Formalization Note** Raw data and encodings are those of the definition `STOC2027BoolCSP_Approximation_RawDataU`; polynomial time is `Turing.MultiTapeTM.ComputableInPolyTime`.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission resource paper), Section 7 (Implementation, pp. 12-16)

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU

namespace STOC2027BoolCSP.Approximation.Raw

open Turing.MultiTapeTM

/-- The rational ellipsoid solver of (32) runs in polynomial time on raw data. -/
theorem sdp_polytime (k : ℕ) (hk : 5 ≤ k) :
    ∃ f : RawInst × ℚ → RawMat,
      ComputableInPolyTime f (encPair encRawInst Encoding.encRat) encRawMat ∧
      ∀ C : ConjInstance k, C.Normalized → ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
        f (rawConj C, τ) = rawGram (SDPSolver.sdpSolve C τ) := by sorry

end STOC2027BoolCSP.Approximation.Raw
