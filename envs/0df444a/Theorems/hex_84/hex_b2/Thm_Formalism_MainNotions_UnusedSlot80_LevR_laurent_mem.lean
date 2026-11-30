-- Prove2me | Theorems.hex_84.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_LevR_laurent_mem
-- name    : Formalism.MainNotions.UnusedSlot80.LevR.laurent_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:10.4414+00:00
-- url     : https://prove2.me/theorems/84b29bfc-1e67-5dfd-a99c-11422bd782e4
-- title:
--   Lev R: laurent mem
-- statement:
--   The Lev R construction uses the laurent mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L56-L58

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {R M : Type} [Field R] [AddCommGroup M] [Module R M]

theorem Formalism.MainNotions.UnusedSlot80.LevR.laurent_mem (F : ℤ → Submodule R M) (hF : Monotone F) {f : ℤ → M} (hf : ∀ k, f k ∈ F k)
    (u : PowerSeries R) (k : ℤ) : ∑ᶠ j : ℕ, PowerSeries.coeff j u • f (k - j) ∈ F k := by sorry
