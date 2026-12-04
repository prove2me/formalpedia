-- Prove2me | Theorems.hex_c9.hex_8d.Thm_P2M_GroundTheory_Heights__Theta_schwartzBruhatPoints_prodSlice_mem_162b7c40287a
-- name    : P2M_GroundTheory_Heights__Theta_schwartzBruhatPoints_prodSlice_mem_162b7c40287a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:34.089558+00:00
-- url     : https://prove2.me/theorems/c98d47a4-aca1-598f-ac50-2e0b8d0f31a4
-- title:
--   P2 M Ground Theory Heights  Theta schwartz Bruhat Points prod Slice mem 162b7c40287a: P2 M Ground Theory Heights  Theta schwartz Bruhat Points prod Slice mem 162b7c40287a
-- statement:
--   The P2 M Ground Theory Heights  Theta schwartz Bruhat Points prod Slice mem 162b7c40287a construction uses the P2 M Ground Theory Heights  Theta schwartz Bruhat Points prod Slice mem 162b7c40287a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L209-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L209-L218

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  TensorProduct Module
open scoped NumberField.AdeleRing SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
variable {K W P₁ P₂ Q₁ Q₂ : Type*} [Field K] [NumberField K] [AddCommGroup W] [Module K W]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
  [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup Q₂] [Module K Q₂]
  {ω : LinearMap.BilinForm K W}

theorem P2M_GroundTheory_Heights__Theta_schwartzBruhatPoints_prodSlice_mem_162b7c40287a [FiniteDimensional K P₁] [FiniteDimensional K P₂]
    {φ : AdelicPoints K (P₁ × P₂) → ℂ} (hφ : φ ∈ schwartzBruhatPoints K (P₁ × P₂))
    (p₁ : AdelicPoints K P₁) :
    (fun p ↦ φ ((adelicProdEquiv K P₁ P₂).symm (p₁, p))) ∈ schwartzBruhatPoints K P₂ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«schwartzBruhatPoints_prodSlice_mem» := P2M_GroundTheory_Heights__Theta_schwartzBruhatPoints_prodSlice_mem_162b7c40287a
