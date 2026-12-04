-- Prove2me | Theorems.hex_54.hex_66.Thm_P2M_Formalism_FourierDecayAlt_P_PBE_ckOn_continuousOn__bd5734104d00
-- name    : P2M_Formalism_FourierDecayAlt_P_PBE_ckOn_continuousOn__bd5734104d00
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:34:12.512683+00:00
-- url     : https://prove2.me/theorems/54660bbe-5f77-5e1d-bb91-286af08b7350
-- title:
--   P2 M Formalism Fourier Decay Alt P PBE ck On continuous On  bd5734104d00: P2 M Formalism Fourier Decay Alt P PBE ck On continuous On  bd5734104d00
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBE ck On continuous On  bd5734104d00 construction uses the P2 M Formalism Fourier Decay Alt P PBE ck On continuous On  bd5734104d00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L458-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L458-L465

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

theorem P2M_Formalism_FourierDecayAlt_P_PBE_ckOn_continuousOn__bd5734104d00 {m : ℕ∞} {UU : Set (B.Mat k r)} (hUU : UU ⊆ B.GV k r) {f : B.Mat k r → E}
    (h : B.CkOn m UU f) : ContinuousOn f UU := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBE».«ckOn_continuousOn'» := P2M_Formalism_FourierDecayAlt_P_PBE_ckOn_continuousOn__bd5734104d00
