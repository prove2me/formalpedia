-- Prove2me | Theorems.hex_95.hex_6f.Thm_Formalism_MainNotions_Proposition5Numerics_posU_le_iff
-- name    : Formalism.MainNotions.Proposition5Numerics.posU_le_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:05:18.109068+00:00
-- url     : https://prove2.me/theorems/956f624d-c5c7-52f8-bdc9-2b1b2ceb045a
-- title:
--   Proposition5 Numerics: pos U le iff
-- statement:
--   The Proposition5 Numerics construction uses the pos U le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/FrMemLetters.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/FrMemLetters.lean#L69-L72

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_20.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeCubeMul
import Definitions.hex_ff.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ImportsAlt
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.posU_le_iff (hV : Fr.Valid L₁ N₁) (j : ℤ) (a b : ℕ) (ha : a < (Fr.LLset j).card + r)
    (hb : b < (Fr.LLset j).card + r) :
    posU Fr (Fr.LLset j).card j a ≤ posU Fr (Fr.LLset j).card j b ↔ a ≤ b := by sorry
