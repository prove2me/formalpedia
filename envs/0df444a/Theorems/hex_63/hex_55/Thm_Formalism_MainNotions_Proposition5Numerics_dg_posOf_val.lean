-- Prove2me | Theorems.hex_63.hex_55.Thm_Formalism_MainNotions_Proposition5Numerics_dg_posOf_val
-- name    : Formalism.MainNotions.Proposition5Numerics.dg_posOf_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:48:41.915422+00:00
-- url     : https://prove2.me/theorems/635508f3-6fab-5e9e-9a5e-dfa52e68ce6c
-- title:
--   Proposition5 Numerics: dg pos Of val
-- statement:
--   The Proposition5 Numerics construction uses the dg pos Of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L15-L21

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.dg_posOf_val (x : ℤ) : ((posOf n' x).val : ℤ) = x % n' := by sorry
