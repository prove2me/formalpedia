-- Prove2me | Theorems.hex_5e.hex_6b.Thm_Formalism_MainNotions_PairMembershipBlocks_memAtG_of_B
-- name    : Formalism.MainNotions.PairMembershipBlocks.memAtG_of_B
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:42:33.383683+00:00
-- url     : https://prove2.me/theorems/5e6b5edd-fa2c-5f23-9a09-ff4492bdb14a
-- title:
--   Pair Membership Blocks: mem At G of B
-- statement:
--   The Pair Membership Blocks construction uses the mem At G of B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlanePairsOnBlocksAt.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlanePairsOnBlocksAt.lean#L73-L85

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable (sc sL : ℝ) (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
  (dd : Fin n' → ℕ)

theorem Formalism.MainNotions.PairMembershipBlocks.memAtG_of_B (F : MvPolynomial (TV n' (m + 1)) (KK O)) (hdeg : ∀ mo ∈ F.support, ∀ t, ∑ c, mo (t, c) = dd t)
    (h : MemAtB sc sL p O hk Fr deg Y N₁ G' cP dd F) : MemAtG sc sL p O hk Fr deg Y N₁ G' cP F := by sorry
