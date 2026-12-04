-- Prove2me | Theorems.hex_9d.hex_a8.Thm_GlobalTheory_NL_BaseField_map_id_comm
-- name    : GlobalTheory.NL.BaseField.map_id_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:43:22.280654+00:00
-- url     : https://prove2.me/theorems/9da8aeac-5119-533c-b84e-e21a6c93123e
-- title:
--   Base Field: map id comm
-- statement:
--   The Base Field construction uses the map id comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeSpan.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeSpan.lean#L78-L86

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
import Definitions.hex_63.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.BaseField

theorem GlobalTheory.NL.BaseField.map_id_comm {O R M M' : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M] [Module O M]
    [AddCommGroup M'] [Module O M'] (e : M →ₗ[O] M') (f : R →ₗ[O] R) (a : M →ₗ[O] M) (a' : M' →ₗ[O] M')
    (h : ∀ t, e (a t) = a' (e t)) (x : R ⊗[O] M) :
    TensorProduct.map (LinearMap.id : R →ₗ[O] R) e (TensorProduct.map f a x) =
      TensorProduct.map f a' (TensorProduct.map LinearMap.id e x) := by sorry
