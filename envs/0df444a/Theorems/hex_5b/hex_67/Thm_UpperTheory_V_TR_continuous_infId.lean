-- Prove2me | Theorems.hex_5b.hex_67.Thm_UpperTheory_V_TR_continuous_infId
-- name    : UpperTheory.V.TR.continuous_infId
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:38.072865+00:00
-- url     : https://prove2.me/theorems/5b679387-064b-5cda-9d3e-6c85ca6b803a
-- title:
--   TR: continuous inf Id
-- statement:
--   The TR construction uses the continuous inf Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RealCusp.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RealCusp.lean#L40-L42

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Theorems.hex_5a.hex_65.Thm_GlobalTheory_CuspRep_continuous_infId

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

theorem UpperTheory.V.TR.continuous_infId : Continuous (infId E) := by sorry
