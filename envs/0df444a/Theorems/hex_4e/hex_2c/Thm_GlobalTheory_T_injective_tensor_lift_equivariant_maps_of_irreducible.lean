-- Prove2me | Theorems.hex_4e.hex_2c.Thm_GlobalTheory_T_injective_tensor_lift_equivariant_maps_of_irreducible
-- name    : GlobalTheory.T.injective_tensor_lift_equivariant_maps_of_irreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:34:44.139234+00:00
-- url     : https://prove2.me/theorems/4e2c6db1-1932-58a2-9238-02d6eeeafeb0
-- title:
--   T: injective tensor lift equivariant maps of irreducible
-- statement:
--   The T construction uses the injective tensor lift equivariant maps of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveTensorLiftEquivariantMapsOfIrreducibleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveTensorLiftEquivariantMapsOfIrreducibleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorLiftEquivariantMapsOfIrreducible
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorLiftEquivariantMapsOfIrreducibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.injective_tensor_lift_equivariant_maps_of_irreducible : ∀ (H X Y : Type) [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ H X) (ρ : Representation ℂ H Y), ρ.IsIrreducible → (∀ T : ρ.IntertwiningMap ρ, ∃ c : ℂ, ∀ v, T v = c • v) → ∀ (M : Submodule ℂ (Y →ₗ[ℂ] X)), (∀ φ ∈ M, ∀ g v, φ (ρ g v) = τ g (φ v)) → Function.Injective (TensorProduct.lift M.subtype) := by sorry
