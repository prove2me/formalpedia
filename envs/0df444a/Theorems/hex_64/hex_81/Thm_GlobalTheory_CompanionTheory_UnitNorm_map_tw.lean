-- Prove2me | Theorems.hex_64.hex_81.Thm_GlobalTheory_CompanionTheory_UnitNorm_map_tw
-- name    : GlobalTheory.CompanionTheory.UnitNorm.map_tw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:11:10.435797+00:00
-- url     : https://prove2.me/theorems/6481be82-a3c4-4bab-8ec7-56a4ff06cb1b
-- title:
--   Unit Norm: map tw
-- statement:
--   The Unit Norm construction uses the map tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapThirdProperty.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapThirdProperty.lean#L36-L44

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_30.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneAddJacobsonTensorStatement
import Definitions.hex_26.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFiniteAlgebraJacobsonRadicalStatement
import Definitions.hex_eb.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModuleAdicCompleteStatement
import Definitions.hex_90.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorIdealMapInjectiveStatement
import Definitions.hex_d3.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapCongruenceStatement
import Definitions.hex_76.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicAlgebraHilbertNinetyStatement
import Definitions.hex_2d.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapThirdProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
noncomputable section
variable {O O' R : Type} [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R]

theorem GlobalTheory.CompanionTheory.UnitNorm.map_tw (τ : O' ≃ₐ[O] O') (j : ℕ) (s : O' ⊗[O] R) :
    Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id O R) (tw τ j s) = tw τ (j + 1) s := by sorry
