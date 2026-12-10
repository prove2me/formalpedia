-- Prove2me | Theorems.hex_d0.hex_fb.Thm_P2M_Formalism_MainNotions_PairMembershipBlocks_mem_Pol__f0c258606e91
-- name    : P2M_Formalism_MainNotions_PairMembershipBlocks_mem_Pol__f0c258606e91
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T05:49:12.360647+00:00
-- url     : https://prove2.me/theorems/d0fb7e3b-4622-5380-95b9-e5e5398393be
-- title:
--   P2 M Formalism Main Notions Pair Membership Blocks mem Pol  f0c258606e91: P2 M Formalism Main Notions Pair Membership Blocks mem Pol  f0c258606e91
-- statement:
--   The P2 M Formalism Main Notions Pair Membership Blocks mem Pol  f0c258606e91 construction uses the P2 M Formalism Main Notions Pair Membership Blocks mem Pol  f0c258606e91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValuationGeOfLeAddOne.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValuationGeOfLeAddOne.lean#L61-L69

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

theorem P2M_Formalism_MainNotions_PairMembershipBlocks_mem_Pol__f0c258606e91 {d : ι → ℕ} {F : MvPolynomial (ι × Fin n) R} :
    F ∈ Pol R n d ↔ ∀ m ∈ F.support, ∀ i, multideg m i = d i := by sorry

alias «Formalism».«MainNotions».«PairMembershipBlocks».«mem_Pol'» := P2M_Formalism_MainNotions_PairMembershipBlocks_mem_Pol__f0c258606e91
