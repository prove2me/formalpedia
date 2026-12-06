-- Prove2me | Theorems.hex_80.hex_c1.Thm_GlobalTheory_MaxIdealPow_aeval_eq_coeff_zero_add
-- name    : GlobalTheory.MaxIdealPow.aeval_eq_coeff_zero_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:02:28.484524+00:00
-- url     : https://prove2.me/theorems/80c1381f-f655-5e70-b1d0-c2a337c0278e
-- title:
--   Max Ideal Pow: aeval eq coeff zero add
-- statement:
--   The Max Ideal Pow construction uses the aeval eq coeff zero add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPowValuationLtOfIntegralAlgClosurePlace.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPowValuationLtOfIntegralAlgClosurePlace.lean#L12-L21

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_68.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowValuationLtOfIntegralAlgClosurePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.MaxIdealPow
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.MaxIdealPow.aeval_eq_coeff_zero_add (A : ValuationSubring Ω) (g : ℤ[X]) {y : Ω} (hy : y ∈ A) :
    ∃ w ∈ A, aeval y g = ((g.coeff 0 : ℤ) : Ω) + y * w := by sorry
