-- Prove2me | Theorems.hex_c0.hex_15.Thm_Formalism_MainNotions_PairMembershipBlocks_memAtLe_iff
-- name    : Formalism.MainNotions.PairMembershipBlocks.memAtLe_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:41:47.156609+00:00
-- url     : https://prove2.me/theorems/c0151afb-afcc-50e0-b2e0-1b2a5a6d15e2
-- title:
--   Pair Membership Blocks: mem At Le iff
-- statement:
--   The Pair Membership Blocks construction uses the mem At Le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/UpdDModelLet.lean#L144-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/UpdDModelLet.lean#L144-L157

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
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

theorem Formalism.MainNotions.PairMembershipBlocks.memAtLe_iff (sc sL : ℝ) (loss : ℤ → ℕ → ℝ) (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ)
    (Y : ℝ) (N₁ G' cP : ℕ) (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    MemAtLe sc sL loss p O hk Fr deg Y N₁ G' cP F ↔
      ∀ (J : ℕ) [NeZero J] (Dt : SignedChainData p O r J), Base Fr p Dt → MemLev sc sL loss p O hk Fr deg Y N₁ G' cP Dt F := by sorry
