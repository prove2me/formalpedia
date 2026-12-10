-- Prove2me | Theorems.hex_4f.hex_39.Thm_Formalism_MainNotions_LetterSubstitution_phExp_single
-- name    : Formalism.MainNotions.LetterSubstitution.phExp_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:46:54.016876+00:00
-- url     : https://prove2.me/theorems/4f3981ae-2de7-5827-a3dd-900b30f7c861
-- title:
--   Letter Substitution: ph Exp single
-- statement:
--   The Letter Substitution construction uses the ph Exp single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/PhMonomialMul.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/PhMonomialMul.lean#L42-L48

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_2a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_PhMonomialMul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.TraceSpectra
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
  (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.LetterSubstitution.phExp_single (v : ML J Dt.nL r × Fin r) (k : ℕ) :
    phExp Dt (Finsupp.single v k) = Finsupp.single (phV Dt v) (phW Dt v * k) := by sorry
