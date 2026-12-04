-- Prove2me | Theorems.hex_6d.hex_1e.Thm_GlobalTheory_JointHarm_OrbitMap_bottom_move
-- name    : GlobalTheory.JointHarm.OrbitMap.bottom_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:54.377599+00:00
-- url     : https://prove2.me/theorems/6d1e0ab9-4377-5ff0-aa30-b5e83987529e
-- title:
--   Orbit Map: bottom move
-- statement:
--   The Orbit Map construction uses the bottom move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightVectorTransfer.lean#L108-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightVectorTransfer.lean#L108-L125

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_9b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestWeightMatrixCoefficientDependsOnWeight
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinearMapOfGram
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestWeightVectorTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.JointHarm
open scoped Classical
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.OrbitMap
variable {ι : Type} {n : ℕ}
variable {P : Type} [AddCommGroup P] [Module ℂ P] {B : P →ₗ⋆[ℂ] P →ₗ[ℂ] ℂ}
  {ϖ : (ι → Matrix (Fin n) (Fin n) ℂ) → Module.End ℂ P} {ε : ι → Fin n → Bool} {μ : ι → Fin n → ℝ}

theorem GlobalTheory.JointHarm.OrbitMap.bottom_move (h : IsHolFam ε B ϖ) {x : P} (hx : IsBotFam ε ϖ μ x) {τ : ι}
    {v : ι → Matrix (Fin n) (Fin n) ℂ} (hv : ∀ σ, v σ ∈ Formalism.REAL.Kset (ε σ)) (hτ : v τ = 1) :
    IsBottom (ε τ) (fun g => ϖ (Pi.mulSingle τ g)) (μ τ) (ϖ v x) := by sorry
