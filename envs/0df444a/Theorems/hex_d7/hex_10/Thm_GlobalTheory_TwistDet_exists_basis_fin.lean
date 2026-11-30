-- Prove2me | Theorems.hex_d7.hex_10.Thm_GlobalTheory_TwistDet_exists_basis_fin
-- name    : GlobalTheory.TwistDet.exists_basis_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:15:18.605557+00:00
-- url     : https://prove2.me/theorems/d7108757-a15a-4f58-97bb-f1b714d91f74
-- title:
--   Twist Det: exists basis fin
-- statement:
--   The Twist Det construction uses the exists basis fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSpanMatrixEqValDet.lean#L421-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSpanMatrixEqValDet.lean#L421-L443

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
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

theorem GlobalTheory.TwistDet.exists_basis_fin {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {W : Type} [AddCommGroup W]
    [Module O W] [Module (FractionRing O) W] [IsScalarTower O (FractionRing O) W] {n : ℕ} {th : Fin n → W}
    {B : Submodule O W} (hB : B.FG) (hth : LinearIndependent O th)
    (hsp : Submodule.span (FractionRing O) (Set.range th) = Submodule.span (FractionRing O) (B : Set W)) :
    ∃ bs : Fin n → W, LinearIndependent O bs ∧ Submodule.span O (Set.range bs) = B := by sorry
