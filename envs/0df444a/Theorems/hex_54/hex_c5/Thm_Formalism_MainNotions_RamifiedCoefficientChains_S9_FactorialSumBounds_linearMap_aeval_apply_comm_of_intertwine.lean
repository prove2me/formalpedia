-- Prove2me | Theorems.hex_54.hex_c5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_linearMap_aeval_apply_comm_of_intertwine
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.linearMap_aeval_apply_comm_of_intertwine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:40.182583+00:00
-- url     : https://prove2.me/theorems/54c587b4-e910-4ad3-94cd-6aab46df8124
-- title:
--   Factorial Sum Bounds: linear Map aeval apply comm of intertwine
-- statement:
--   The Factorial Sum Bounds construction uses the linear Map aeval apply comm of intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsMemMapEqSmul.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsMemMapEqSmul.lean#L30-L35

import Mathlib
import Definitions.hex_1a.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsMemMapEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Polynomial
variable {O M₁ M₂ : Type*} [CommRing O] [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂]
  [Module O M₂]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.linearMap_aeval_apply_comm_of_intertwine (f : M₁ →ₗ[O] M₂) (d₁ : M₁ →ₗ[O] M₁) (d₂ : M₂ →ₗ[O] M₂)
    (hf : ∀ y, f (d₁ y) = d₂ (f y)) (P : O[X]) (y : M₁) :
    f (aeval d₁ P y) = aeval d₂ P (f y) := by sorry
