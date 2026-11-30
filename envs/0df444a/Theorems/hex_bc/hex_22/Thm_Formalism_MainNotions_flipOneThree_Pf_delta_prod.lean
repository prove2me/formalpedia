-- Prove2me | Theorems.hex_bc.hex_22.Thm_Formalism_MainNotions_flipOneThree_Pf_delta_prod
-- name    : Formalism.MainNotions.flipOneThree.Pf.delta_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:58:58.38822+00:00
-- url     : https://prove2.me/theorems/bc22d5d6-adbc-580d-9df4-096189cbfa32
-- title:
--   Pf: delta prod
-- statement:
--   The Pf construction uses the delta prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsTwoWeightIff.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsTwoWeightIff.lean#L38-L40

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

theorem Formalism.MainNotions.flipOneThree.Pf.delta_prod (K : Type) [Field K] (m : ℕ) (F : Bool → MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    deltaB K m (∏ b, blockEmb K b (F b)) = F true * F false := by sorry
