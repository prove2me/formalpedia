-- Prove2me | Theorems.hex_b1.hex_c0.Thm_UpperTheory_surjective_eval_coordBlowupSubst_pushout_of_flat
-- name    : UpperTheory.surjective_eval_coordBlowupSubst_pushout_of_flat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:33:38.976545+00:00
-- url     : https://prove2.me/theorems/b1c0e9cd-6ac5-472b-b39d-59a7db7d8fb1
-- title:
--   Upper Theory: surjective eval coord Blowup Subst pushout of flat
-- statement:
--   The Upper Theory construction uses the surjective eval coord Blowup Subst pushout of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SurjectiveEvalCoordBlowupSubstPushoutOfFlat.lean#L7-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SurjectiveEvalCoordBlowupSubstPushoutOfFlat.lean#L7-L212

import Mathlib
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_a5.hex_f4.Def_Development_AutomorphicArithmetic_WhittakerHecke_SurjectiveEvalCoordBlowupSubstPushoutOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup FunctorialResolution.EmbeddedResolution

theorem UpperTheory.surjective_eval_coordBlowupSubst_pushout_of_flat :
    ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {D : ℕ}
        (φ : MvPolynomial (Fin D) A →+* B) (_ : φ.Flat) (j : Fin D) (β : B →+* C) (ρ : MvPolynomial (Fin D) A →+* C)
        (_ : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (coordBlowupSubst A Finset.univ j).toRingHom)
          (CommRingCat.ofHom β) (CommRingCat.ofHom ρ)),
        Function.Surjective (MvPolynomial.eval₂Hom β (fun k : Fin D => if k = j then (1 : C) else ρ (MvPolynomial.X k))) ∧
        RingHom.ker (MvPolynomial.eval₂Hom β (fun k : Fin D => if k = j then (1 : C) else ρ (MvPolynomial.X k))) =
          Ideal.span (insert (MvPolynomial.X j - 1) (Set.range fun k => MvPolynomial.C (φ (MvPolynomial.X k)) -
            MvPolynomial.C (φ (MvPolynomial.X j)) * MvPolynomial.X k)) ∧
        β (φ (MvPolynomial.X j)) ∈ nonZeroDivisors C := by sorry
