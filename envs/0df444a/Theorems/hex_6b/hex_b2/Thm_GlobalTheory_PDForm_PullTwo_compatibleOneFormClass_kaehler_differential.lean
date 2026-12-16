-- Prove2me | Theorems.hex_6b.hex_b2.Thm_GlobalTheory_PDForm_PullTwo_compatibleOneFormClass_kaehler_differential
-- name    : GlobalTheory.PDForm.PullTwo.compatibleOneFormClass_kaehler_differential
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:32:33.995608+00:00
-- url     : https://prove2.me/theorems/6bb27a8c-0778-53e7-8a2e-fcb13c3b60c6
-- title:
--   Pull Two: compatible One Form Class kaehler differential
-- statement:
--   The Pull Two construction uses the compatible One Form Class kaehler differential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamDegreeTwoClassPullbackOfCoboundary.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamDegreeTwoClassPullbackOfCoboundary.lean#L38-L42

import Mathlib
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedPre
import Definitions.hex_aa.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFormsBijectiveDegreeOneTwoStatement
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDegreeTwoClassPullbackOfCoboundary
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.PullTwo
variable {D : Data} (Λ : Lift D)

theorem GlobalTheory.PDForm.PullTwo.compatibleOneFormClass_kaehler_differential (U : AffOp D.X) (b : Sec D.s U.unop.1) :
    j1 Λ U (KaehlerDifferential.D D.R _ b) = kd0 D.R (Λ.L.obj U).δ (Λ.e U b) := by sorry
