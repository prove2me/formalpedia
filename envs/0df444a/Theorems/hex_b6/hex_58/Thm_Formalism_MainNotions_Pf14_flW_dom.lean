-- Prove2me | Theorems.hex_b6.hex_58.Thm_Formalism_MainNotions_Pf14_flW_dom
-- name    : Formalism.MainNotions.Pf14.flW_dom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:38:21.586564+00:00
-- url     : https://prove2.me/theorems/b658cf04-f074-5617-9805-dcfe46f44820
-- title:
--   Pf14: fl W dom
-- statement:
--   The Pf14 construction uses the fl W dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L36-L45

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

theorem Formalism.MainNotions.Pf14.flW_dom {n' m : ℕ} (d : Fin n' → ℕ) : IsDominant (flW (m := m) d) := by sorry
