-- Prove2me | Theorems.hex_5f.hex_f0.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_mono
-- name    : Formalism.MainNotions.G.symbolGeneratorData.letter_enum_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:07.791811+00:00
-- url     : https://prove2.me/theorems/5ff04a4c-65df-540c-8ddf-ff54b1e64afe
-- title:
--   symbol Generator Data: letter enum mono
-- statement:
--   The symbol Generator Data construction uses the letter enum mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L91-L92

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.letter_enum_mono (j : ℤ) {i i' : Fin (Mj F j)} (h : i ≤ i') : eL F j i ≤ eL F j i' := by sorry
