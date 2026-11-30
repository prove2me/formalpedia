-- Prove2me | Theorems.hex_84.hex_00.Thm_Formalism_MainNotions_Pf14_norm_index_count_bound
-- name    : Formalism.MainNotions.Pf14.norm_index_count_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:36.072521+00:00
-- url     : https://prove2.me/theorems/840013a5-8a75-5966-8d4c-1365aca50412
-- title:
--   Pf14: norm index count bound
-- statement:
--   The Pf14 construction uses the norm index count bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L85-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L85-L107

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

theorem Formalism.MainNotions.Pf14.norm_index_count_bound (A A' x u dV Pi q : ℝ) (nb n2 : ℕ) (hA : A ≤ A') (hx : 0 ≤ x) (hu : 0 ≤ u) (hdV : 0 ≤ dV)
    (hPi : 0 ≤ Pi) (hq : 0 < q) (h1 : q⁻¹ * ((1 - A * x) * Pi) ≤ nb) (h2 : u * dV ≤ Pi * n2) :
    (1 - A' * x) * u * dV / q ≤ ((nb * n2 : ℕ) : ℝ) := by sorry
