-- Prove2me | Theorems.hex_ac.hex_23.Thm_GlobalTheory_LKTrip_simR_bc
-- name    : GlobalTheory.LKTrip.simR_bc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:06:50.404281+00:00
-- url     : https://prove2.me/theorems/ac23db09-ac92-4e61-bf88-930ee3a8d900
-- title:
--   LKTrip: sim R bc
-- statement:
--   The LKTrip construction uses the sim R bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L137-L138

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
variable (F : Type) [Field F] [NumberField F] [IsCMField F] {n : ℕ} (H : Matrix (Fin n) (Fin n) F)
variable {F H}

theorem GlobalTheory.LKTrip.simR_bc (R : Type) [CommRing R] [Algebra ℚ R] (g : GQpts F H) :
    ((simR R (bc R g) : Rˣ) : R) = algebraMap ℚ R (simQ g : ℚ) := by sorry
