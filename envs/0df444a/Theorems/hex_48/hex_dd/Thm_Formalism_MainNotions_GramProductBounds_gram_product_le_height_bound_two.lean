-- Prove2me | Theorems.hex_48.hex_dd.Thm_Formalism_MainNotions_GramProductBounds_gram_product_le_height_bound_two
-- name    : Formalism.MainNotions.GramProductBounds.gram_product_le_height_bound_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:33.887608+00:00
-- url     : https://prove2.me/theorems/48dd63fc-7fdc-5f30-a093-bda6f0f0ba1d
-- title:
--   Gram Product Bounds: gram product le height bound two
-- statement:
--   The Gram Product Bounds construction uses the gram product le height bound two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L47-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L47-L134

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)

theorem Formalism.MainNotions.GramProductBounds.gram_product_le_height_bound_two (Z : GramM D) {b C CT : ℝ} (hb : 2 ≤ b) (h1T : 1 ≤ ((Tu D u : ℕ) : ℝ))
    (hT : ((Tu D u : ℕ) : ℝ) ≤ b ^ (CT * (D.R.m : ℝ))) (hT' : ((Tu D u' : ℕ) : ℝ) ≤ b ^ (CT * (D.R.m : ℝ)))
    (hr : 1 ≤ D.R.rS) (hC : 3 + 2 * |CT| ≤ C) : localGramProduct D u u' Z ≤ Cnt.HHZ D b C Z := by sorry
