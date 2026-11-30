-- Prove2me | Theorems.hex_a3.hex_89.Thm_GlobalTheory_UnitriSection_eich_mulVec
-- name    : GlobalTheory.UnitriSection.eich_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:17:47.134119+00:00
-- url     : https://prove2.me/theorems/a3899404-0800-4e4c-a10b-abeef502415c
-- title:
--   Unitri Section: eich mul Vec
-- statement:
--   The Unitri Section construction uses the eich mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L55-L59

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)

theorem GlobalTheory.UnitriSection.eich_mulVec (u w : Fin n → A) (c : A) (x : Fin n → A) :
    eich s J u w c *ᵥ x = x + Formalism.UG.hform s J u x • w
      + (c * Formalism.UG.hform s J u x - Formalism.UG.hform s J w x) • u := by sorry
