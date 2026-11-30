-- Prove2me | Theorems.hex_7e.hex_d4.Thm_Formalism_MainNotions_Pf14_level_lower_bound_terms
-- name    : Formalism.MainNotions.Pf14.level_lower_bound_terms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:38:33.338832+00:00
-- url     : https://prove2.me/theorems/7ed48b14-1029-54d0-96f8-30e6223c9a6e
-- title:
--   Pf14: level lower bound terms
-- statement:
--   The Pf14 construction uses the level lower bound terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L151-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L151-L166

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.Pf14.level_lower_bound_terms (Cdeg CLa C Ct0 : ℝ) (h1 : |Cdeg| ≤ Ct0) (h3 : |CLa| ≤ C)
    (p N N₁ Ns L₁ G' k : ℕ) (hNs : Ns ≤ N₁) (hp : 1 ≤ p) (hk : 1 ≤ k) (a : ℝ) (ha : 1 ≤ a) :
    Cdeg * (N : ℝ) * (CLa * (Ns : ℝ) ^ 2 * Real.log a * a / ((p : ℝ) * (k : ℝ)) + a * (p : ℝ) ^ (-(L₁ : ℤ)) +
      (k : ℝ) * (p : ℝ) ^ G') ≤ t0 C Ct0 p N N₁ L₁ G' k a := by sorry
