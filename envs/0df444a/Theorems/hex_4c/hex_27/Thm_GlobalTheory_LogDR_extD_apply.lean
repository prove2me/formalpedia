-- Prove2me | Theorems.hex_4c.hex_27.Thm_GlobalTheory_LogDR_extD_apply
-- name    : GlobalTheory.LogDR.extD_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:03:52.322714+00:00
-- url     : https://prove2.me/theorems/4c275f51-6f69-5798-804c-581a5f7675d8
-- title:
--   Log DR: ext D apply
-- statement:
--   The Log DR construction uses the ext D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsEulerContraction.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsEulerContraction.lean#L26-L26

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneFormMapEqKaehlerDifferentialMap
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.LogDR
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.extD_apply (η : abelian₂ K) : extD K η = CechDR.dDR ℤ K η := by sorry
