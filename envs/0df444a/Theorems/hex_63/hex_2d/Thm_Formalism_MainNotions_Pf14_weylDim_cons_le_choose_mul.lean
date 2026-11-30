-- Prove2me | Theorems.hex_63.hex_2d.Thm_Formalism_MainNotions_Pf14_weylDim_cons_le_choose_mul
-- name    : Formalism.MainNotions.Pf14.weylDim_cons_le_choose_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:35:57.946833+00:00
-- url     : https://prove2.me/theorems/632d74bb-e6c7-5a73-8544-4cc19755cbd6
-- title:
--   Pf14: weyl Dim cons le choose mul
-- statement:
--   The Pf14 construction uses the weyl Dim cons le choose mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/WeylDimShift.lean#L12-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/WeylDimShift.lean#L12-L63

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b0.hex_ac.Def_Formalism_PolynomialDimension_MultinomialDepth_FrameMultinomialBoundHolds
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.CountingSumsFrames

theorem Formalism.MainNotions.Pf14.weylDim_cons_le_choose_mul (m : ℕ) (mu : Fin (m + 1) → ℤ) (a' : ℕ) (c₀ : ℕ) (a : ℝ) (ha : 0 < a) (hanti : Antitone mu)
    (hmu : ∀ i, 0 ≤ mu i ∧ mu i ≤ c₀) (haa' : a ≤ a') :
    (1 - ((m : ℝ) + 2) * c₀ / a) * (weylDim (m + 2) (Fin.cons ((a' : ℤ) + mu 0) mu) : ℝ) ≤
      ((a' + m + 1).choose (m + 1) : ℝ) * (weylDim (m + 1) mu : ℝ) := by sorry
