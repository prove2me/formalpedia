-- Prove2me | Theorems.hex_61.hex_35.Thm_Formalism_MainNotions_PairMembershipBlocks_pderiv_eq_zero_of_deg
-- name    : Formalism.MainNotions.PairMembershipBlocks.pderiv_eq_zero_of_deg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:25:31.279489+00:00
-- url     : https://prove2.me/theorems/6135a1cb-d98f-5f48-af97-903a0530bd1e
-- title:
--   Pair Membership Blocks: pderiv eq zero of deg
-- statement:
--   The Pair Membership Blocks construction uses the pderiv eq zero of deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValuationGeOfLeAddOne.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValuationGeOfLeAddOne.lean#L117-L126

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_df.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TwistSubXMemSupported
import Definitions.hex_4d.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValuationGeOfLeAddOne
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
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G2
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ}

theorem Formalism.MainNotions.PairMembershipBlocks.pderiv_eq_zero_of_deg {d : ι → ℕ} (x0 : ι) (a : Fin n) (h0 : d x0 = 0)
    {H : MvPolynomial (ι × Fin n) R} (hH : H ∈ Pol R n d) : pderiv (x0, a) H = 0 := by sorry
