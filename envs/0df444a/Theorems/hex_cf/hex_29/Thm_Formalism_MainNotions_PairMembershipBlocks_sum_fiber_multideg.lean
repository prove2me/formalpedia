-- Prove2me | Theorems.hex_cf.hex_29.Thm_Formalism_MainNotions_PairMembershipBlocks_sum_fiber_multideg
-- name    : Formalism.MainNotions.PairMembershipBlocks.sum_fiber_multideg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:41:13.323125+00:00
-- url     : https://prove2.me/theorems/cf291b4a-eb11-55b0-a79e-c5e0ebd63a9d
-- title:
--   Pair Membership Blocks: sum fiber multideg
-- statement:
--   The Pair Membership Blocks construction uses the sum fiber multideg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/SumFiberMultideg.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/SumFiberMultideg.lean#L11-L29

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_57.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SumFiberMultideg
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.MainNotions.TestSideWords.TwistedFiltration.G3

theorem Formalism.MainNotions.PairMembershipBlocks.sum_fiber_multideg {r : ℕ} (μ : ℤ × Fin r →₀ ℕ) (y : ℤ) :
    ∑ v ∈ μ.support, (if v.1 = y then μ v else 0) = multideg μ y := by sorry
