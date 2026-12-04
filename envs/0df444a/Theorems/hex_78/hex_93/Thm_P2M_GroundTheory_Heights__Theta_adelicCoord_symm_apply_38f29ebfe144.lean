-- Prove2me | Theorems.hex_78.hex_93.Thm_P2M_GroundTheory_Heights__Theta_adelicCoord_symm_apply_38f29ebfe144
-- name    : P2M_GroundTheory_Heights__Theta_adelicCoord_symm_apply_38f29ebfe144
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:29.80122+00:00
-- url     : https://prove2.me/theorems/78937767-9390-533a-8b6d-8ac063ca1118
-- title:
--   P2 M Ground Theory Heights  Theta adelic Coord symm apply 38f29ebfe144: P2 M Ground Theory Heights  Theta adelic Coord symm apply 38f29ebfe144
-- statement:
--   The P2 M Ground Theory Heights  Theta adelic Coord symm apply 38f29ebfe144 construction uses the P2 M Ground Theory Heights  Theta adelic Coord symm apply 38f29ebfe144 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L46-L49

import Mathlib
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix Module TensorProduct
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical nonZeroDivisors
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K]
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_adelicCoord_symm_apply_38f29ebfe144 (b : Basis ι K X) (x : ι → 𝔸[K]) :
    (adelicCoord b).symm x = ∑ i, x i • ((1 : 𝔸[K]) ⊗ₜ[K] b i) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«adelicCoord_symm_apply» := P2M_GroundTheory_Heights__Theta_adelicCoord_symm_apply_38f29ebfe144
