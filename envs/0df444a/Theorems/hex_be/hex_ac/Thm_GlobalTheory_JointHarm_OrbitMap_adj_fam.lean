-- Prove2me | Theorems.hex_be.hex_ac.Thm_GlobalTheory_JointHarm_OrbitMap_adj_fam
-- name    : GlobalTheory.JointHarm.OrbitMap.adj_fam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:42.770054+00:00
-- url     : https://prove2.me/theorems/beacb2bc-2a43-5c13-a449-2924880d385a
-- title:
--   Orbit Map: adj fam
-- statement:
--   The Orbit Map construction uses the adj fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightVectorTransfer.lean#L89-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightVectorTransfer.lean#L89-L106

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

theorem GlobalTheory.JointHarm.OrbitMap.adj_fam [Fintype ι] (h : IsHolFam ε B ϖ) (u : ι → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ σ, u σ ∈ Formalism.REAL.Kset (ε σ)) :
    ∀ a b, B (ϖ u a) b = B a (ϖ (fun σ => (u σ)ᴴ) b) := by sorry
