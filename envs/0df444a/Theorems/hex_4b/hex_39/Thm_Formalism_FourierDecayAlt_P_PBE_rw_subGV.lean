-- Prove2me | Theorems.hex_4b.hex_39.Thm_Formalism_FourierDecayAlt_P_PBE_rw_subGV
-- name    : Formalism.FourierDecayAlt.P.PBE.rw_subGV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:46:11.997667+00:00
-- url     : https://prove2.me/theorems/4b39f80f-2c53-5517-8041-449e400cace9
-- title:
--   PBE: rw sub GV
-- statement:
--   The PBE construction uses the rw sub GV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L289-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L289-L302

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PBE.rw_subGV (v : List (B.Mat k r)) (hv : ∀ X ∈ v, B.inLie k r X) {f h : B.Mat k r → E}
    (hf : B.CkOn ((v.length : ℕ) : ℕ∞) (B.GV k r) f) (hh : B.CkOn ((v.length : ℕ) : ℕ∞) (B.GV k r) h) :
    ∀ g ∈ B.GV k r, B.Rw v (f - h) g = B.Rw v f g - B.Rw v h g := by sorry
