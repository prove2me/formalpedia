-- Prove2me | Theorems.hex_be.hex_0d.Thm_P2M_Formalism_MainNotions_LetterSubstitution_multideg_add__cff83af0b8c6
-- name    : P2M_Formalism_MainNotions_LetterSubstitution_multideg_add__cff83af0b8c6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:15:40.332511+00:00
-- url     : https://prove2.me/theorems/be0d0586-246f-53f5-803f-0e469025553f
-- title:
--   P2 M Formalism Main Notions Letter Substitution multideg add  cff83af0b8c6: P2 M Formalism Main Notions Letter Substitution multideg add  cff83af0b8c6
-- statement:
--   The P2 M Formalism Main Notions Letter Substitution multideg add  cff83af0b8c6 construction uses the P2 M Formalism Main Notions Letter Substitution multideg add  cff83af0b8c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/PhMonomialMul.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/PhMonomialMul.lean#L69-L72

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

theorem P2M_Formalism_MainNotions_LetterSubstitution_multideg_add__cff83af0b8c6 {ι : Type} {n : ℕ} (a b : ι × Fin n →₀ ℕ) (x : ι) :
    multideg (a + b) x = multideg a x + multideg b x := by sorry

alias «Formalism».«MainNotions».«LetterSubstitution».«multideg_add'» := P2M_Formalism_MainNotions_LetterSubstitution_multideg_add__cff83af0b8c6
