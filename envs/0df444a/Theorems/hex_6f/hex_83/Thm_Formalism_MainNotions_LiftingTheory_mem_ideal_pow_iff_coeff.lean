-- Prove2me | Theorems.hex_6f.hex_83.Thm_Formalism_MainNotions_LiftingTheory_mem_ideal_pow_iff_coeff
-- name    : Formalism.MainNotions.LiftingTheory.mem_ideal_pow_iff_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:19:27.248077+00:00
-- url     : https://prove2.me/theorems/6f83ebca-c945-5092-a947-9e3ce17dea56
-- title:
--   Lifting Theory: mem ideal pow iff coeff
-- statement:
--   The Lifting Theory construction uses the mem ideal pow iff coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3291-L3294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3291-L3294

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.LiftingTheory.mem_ideal_pow_iff_coeff (ϖ : O) (k : ℕ) (f : PowerSeries O) :
    f ∈ (Ideal.span {C ϖ, X} : Ideal (PowerSeries O)) ^ k ↔
      ∀ j, coeff j f ∈ Ideal.span {ϖ} ^ (k - j) := by sorry
