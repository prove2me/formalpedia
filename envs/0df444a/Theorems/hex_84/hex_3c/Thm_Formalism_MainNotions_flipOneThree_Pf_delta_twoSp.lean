-- Prove2me | Theorems.hex_84.hex_3c.Thm_Formalism_MainNotions_flipOneThree_Pf_delta_twoSp
-- name    : Formalism.MainNotions.flipOneThree.Pf.delta_twoSp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:59:11.541101+00:00
-- url     : https://prove2.me/theorems/843c0206-1d63-59e6-9f19-d7b325cf4af6
-- title:
--   Pf: delta two Sp
-- statement:
--   The Pf construction uses the delta two Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsTwoWeightIff.lean#L76-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsTwoWeightIff.lean#L76-L95

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
import Definitions.hex_cb.hex_06.Def_Formalism_PolynomialDimension_FinalHar
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.delta_twoSp (K : Type) [Field K] (m a b : ℕ) (hm : 1 ≤ m) :
    ∀ x ∈ twoSp K m a b, deltaB K m x ∈ dualWeyl K (m + 1) (m + 1) (nuOf (wtPQ m a b)) := by sorry
