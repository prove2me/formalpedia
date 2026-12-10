-- Prove2me | Theorems.hex_d0.hex_69.Thm_Formalism_MainNotions_PairMembershipBlocks_inN_le_cost
-- name    : Formalism.MainNotions.PairMembershipBlocks.inN_le_cost
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:39:03.666648+00:00
-- url     : https://prove2.me/theorems/d069aa5f-9ddd-5382-9517-2695c60071bf
-- title:
--   Pair Membership Blocks: in N le cost
-- statement:
--   The Pair Membership Blocks construction uses the in N le cost property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L224-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L224-L231

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (mS : ℕ)
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J] (K : ℕ) [NeZero K]
  (Dt : SignedChainData p O r J)
variable {Fr p deg Y k mS K Dt}

theorem Formalism.MainNotions.PairMembershipBlocks.inN_le_cost {x0 : TL J Dt.nL r} (hG : TouchAt Fr Dt x0) (j : ZMod J) (u u' : ℕ) (hu : u < Dt.nL j + r)
    (hu' : u' ≤ u + 1) : (inN Dt.nL x0 j u' : ℝ) ≤ cost1 Fr (posOf n' (posTL Fr x0)) (segZ j) u := by sorry
