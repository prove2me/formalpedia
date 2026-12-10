-- Prove2me | Theorems.hex_66.hex_81.Thm_Formalism_MainNotions_PairMembershipBlocks_liftMon_w
-- name    : Formalism.MainNotions.PairMembershipBlocks.liftMon_w
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:32:57.129672+00:00
-- url     : https://prove2.me/theorems/66815de4-6b9b-5dcb-96a1-e6be1346ade5
-- title:
--   Pair Membership Blocks: lift Mon w
-- statement:
--   The Pair Membership Blocks construction uses the lift Mon w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DigOKAddInl.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DigOKAddInl.lean#L77-L80

import Definitions.hex_4d.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValuationGeOfLeAddOne
import Definitions.hex_60.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DigOKAddInl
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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.PairMembershipBlocks.liftMon_w (mo : TL J Dt.nL r × Fin r →₀ ℕ) (v : TL J Dt.nL r × Fin r) :
    liftMon Dt mo (Dt.liftVar v) = mo v / Pof Dt v := by sorry
