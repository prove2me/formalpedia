-- Prove2me | Theorems.hex_4c.hex_22.Thm_Formalism_MainNotions_Proposition5Numerics_dg_frame
-- name    : Formalism.MainNotions.Proposition5Numerics.dg_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:43:07.400015+00:00
-- url     : https://prove2.me/theorems/4c22da89-a43c-5f04-8172-7b77a4d519fe
-- title:
--   Proposition5 Numerics: dg frame
-- statement:
--   The Proposition5 Numerics construction uses the dg frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L183-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L183-L198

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
variable {Fr}
variable {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.dg_frame (hV : Fr.Valid L₁ N₁) (j t : ℤ) (ht : posOf n' t ∈ Fr.TT) (h0 : Fr.fr j 0 ≤ t) :
    ∀ i, i < r → t ≤ Fr.fr j i → ∃ i' ≤ i, t = Fr.fr j i' := by sorry
