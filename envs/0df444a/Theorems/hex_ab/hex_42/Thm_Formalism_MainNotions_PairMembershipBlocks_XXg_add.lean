-- Prove2me | Theorems.hex_ab.hex_42.Thm_Formalism_MainNotions_PairMembershipBlocks_XXg_add
-- name    : Formalism.MainNotions.PairMembershipBlocks.XXg_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:10:04.579485+00:00
-- url     : https://prove2.me/theorems/ab4269e7-3672-5ce7-9fb6-b0c3d907410e
-- title:
--   Pair Membership Blocks: XXg add
-- statement:
--   The Pair Membership Blocks construction uses the XXg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L73-L78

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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J] [NeZero r]
  (Dt : SignedChainData p O r J) {d : TL J Dt.nL r → ℕ} {th : ∀ j, Fin (Dt.nch j) → ℝ} {thL : ZMod J → Fin r → ℝ}

theorem Formalism.MainNotions.PairMembershipBlocks.XXg_add {F G : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)} (hF : XXg Dt d th thL F) (hG : XXg Dt d th thL G) :
    XXg Dt d th thL (F + G) := by sorry
