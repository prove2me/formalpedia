-- Prove2me | Theorems.hex_91.hex_3b.Thm_GlobalTheory_TwistDet_sIdx_le_of_coords
-- name    : GlobalTheory.TwistDet.sIdx_le_of_coords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:10:16.479819+00:00
-- url     : https://prove2.me/theorems/913bbfe8-2437-5c3b-b821-95b0910e2d81
-- title:
--   Twist Det: s Idx le of coords
-- statement:
--   The Twist Det construction uses the s Idx le of coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSpanMatrixEqValDet.lean#L272-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSpanMatrixEqValDet.lean#L272-L315

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.IntegralHeckeForms Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet

theorem GlobalTheory.TwistDet.sIdx_le_of_coords {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O']
    [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')]
    (hinj : Function.Injective (algebraMap O O')) {W : Type} [AddCommGroup W] [Module O W] (l : ℕ) {n : ℕ}
    {bs th : Fin n → W} {x : O} {m₀ : Matrix (Fin n) (Fin n) O} {m : Matrix (Fin n) (Fin n) O'}
    {w : Fin n → O' ⊗[O] W} {V : Submodule O W} {T : Submodule O' (O' ⊗[O] W)} (hx : x ≠ 0)
    (hbs : LinearIndependent O bs) (hV : IsLatIn (Submodule.span O (Set.range bs)) V) (hth : ∀ a, th a ∈ V)
    (hm₀ : ∀ a, x • th a = ∑ c, m₀ c a • bs c) (hd₀ : m₀.det ≠ 0)
    (hm : ∀ a, algebraMap O O' x • w a = ∑ c, m c a • (1 : O') ⊗ₜ[O] bs c) (hd : m.det ≠ 0)
    (hT : IsLatIn T (V.baseChange O')) (hw : ∀ a, w a ∈ T) :
    sIdx l ((Submodule.span O (Set.range bs)).baseChange O') T ≤
      sIdx l (Submodule.span O (Set.range bs)) (Submodule.span O (Set.range th)) +
        (nval O' l m.det - nval O l m₀.det) := by sorry
