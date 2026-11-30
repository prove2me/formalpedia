-- Prove2me | Theorems.hex_7b.hex_6c.Thm_UpperTheory_V_TR_det_infGL
-- name    : UpperTheory.V.TR.det_infGL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:39.192298+00:00
-- url     : https://prove2.me/theorems/7b6c3649-085b-5122-af2b-513c85726a16
-- title:
--   TR: det inf GL
-- statement:
--   The TR construction uses the det inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RealCusp.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RealCusp.lean#L71-L80

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Theorems.hex_f3.hex_ee.Thm_GlobalTheory_CuspRep_det_infGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyReal E]
variable {E} {a : ℕ}

theorem UpperTheory.V.TR.det_infGL (y : GL (Fin a) (Rinf E)) :
    GeneralLinearGroup.det (infGL E a y) = infId E (GeneralLinearGroup.det y) := by sorry
