-- Prove2me | Theorems.hex_62.hex_7e.Thm_GlobalTheory_LocAcycDegOne_exists_cyclotomic_root
-- name    : GlobalTheory.LocAcycDegOne.exists_cyclotomic_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:05:35.936281+00:00
-- url     : https://prove2.me/theorems/627e41d6-ec0a-53fb-ae34-a7cfc7aa6963
-- title:
--   Loc Acyc Deg One: exists cyclotomic root
-- statement:
--   The Loc Acyc Deg One construction uses the exists cyclotomic root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyGenericFibreHenselLineSubsing.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyGenericFibreHenselLineSubsing.lean#L24-L34

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerVanishingStatement
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologySpecTwistIndependentStatement
import Definitions.hex_4e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjOfStrictHenselisationPolynomialStatement
import Definitions.hex_d8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianDirectedUnionSubalgebrasStatement
import Definitions.hex_d6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicGenericFibreQuotientStrictHenselisationNoTorsStatement
import Definitions.hex_ab.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyGenericFibreHenselLineSubsing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.LocAcycDegOne
open scoped TensorProduct

theorem GlobalTheory.LocAcycDegOne.exists_cyclotomic_root (q : ℕ) [NeZero q] (T B : Type) [CommRing T] [Nontrivial T] [CommRing B] [Algebra T B] (hT : AIC T) :
    ∃ ζ : B, Polynomial.aeval ζ (Polynomial.cyclotomic q ℤ) = 0 := by sorry
