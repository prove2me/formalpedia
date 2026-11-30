-- Prove2me | Theorems.hex_7e.hex_6e.Thm_GlobalTheory_FieldSize_finiteDimensional_of_sz
-- name    : GlobalTheory.FieldSize.finiteDimensional_of_sz
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:22:15.780086+00:00
-- url     : https://prove2.me/theorems/7e6edd4d-bca0-4d3a-a647-c42a7a804a54
-- title:
--   Field Size: finite Dimensional of sz
-- statement:
--   The Field Size construction uses the finite Dimensional of sz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/FiniteDimensionalOfSz.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/FiniteDimensionalOfSz.lean#L27-L27

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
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
open GlobalTheory GlobalTheory.FieldSize
open NumberField IsDedekindDomain

theorem GlobalTheory.FieldSize.finiteDimensional_of_sz {F : IntermediateField ℚ ℂ} {a b : ℝ} (h : Sz F a b) : FiniteDimensional ℚ F := by sorry
