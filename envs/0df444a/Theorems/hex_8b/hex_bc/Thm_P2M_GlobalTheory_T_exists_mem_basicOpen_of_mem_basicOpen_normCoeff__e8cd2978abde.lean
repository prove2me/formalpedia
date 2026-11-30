-- Prove2me | Theorems.hex_8b.hex_bc.Thm_P2M_GlobalTheory_T_exists_mem_basicOpen_of_mem_basicOpen_normCoeff__e8cd2978abde
-- name    : P2M_GlobalTheory_T_exists_mem_basicOpen_of_mem_basicOpen_normCoeff__e8cd2978abde
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:13.562827+00:00
-- url     : https://prove2.me/theorems/8bbc0876-096e-5abf-84bd-21cbffaea608
-- title:
--   P2 M Global Theory T exists mem basic Open of mem basic Open norm Coeff  e8cd2978abde: P2 M Global Theory T exists mem basic Open of mem basic Open norm Coeff  e8cd2978abde
-- statement:
--   The P2 M Global Theory T exists mem basic Open of mem basic Open norm Coeff  e8cd2978abde construction uses the P2 M Global Theory T exists mem basic Open of mem basic Open norm Coeff  e8cd2978abde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemBasicOpenOfMemBasicOpenNormCoeffStatement.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemBasicOpenOfMemBasicOpenNormCoeffStatement.lean#L13-L16

import Mathlib
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeff
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.NormalDescent
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_mem_basicOpen_of_mem_basicOpen_normCoeff__e8cd2978abde : ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] {V : X.Opens} (hV : IsAffineOpen V)
    [IsDomain Γ(X, V)] [IsIntegrallyClosed Γ(X, V)] (τ : Γ(Y, f ⁻¹ᵁ V)) (x : X) (k : ℕ), x ∈ V → 1 ≤ k →
    x ∈ X.basicOpen (normCoeff (f.app V).hom (f.finite_app V hV) τ k) → ∃ y ∈ Y.basicOpen τ, f y = x := by sorry

alias «GlobalTheory».«T».«exists_mem_basicOpen_of_mem_basicOpen_normCoeff'» := P2M_GlobalTheory_T_exists_mem_basicOpen_of_mem_basicOpen_normCoeff__e8cd2978abde
