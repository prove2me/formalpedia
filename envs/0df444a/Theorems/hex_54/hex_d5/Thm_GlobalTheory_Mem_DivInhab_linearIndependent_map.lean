-- Prove2me | Theorems.hex_54.hex_d5.Thm_GlobalTheory_Mem_DivInhab_linearIndependent_map
-- name    : GlobalTheory.Mem.DivInhab.linearIndependent_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:57:01.565078+00:00
-- url     : https://prove2.me/theorems/54d52611-e253-5fc2-98ad-88ef66f9ea31
-- title:
--   Div Inhab: linear Independent map
-- statement:
--   The Div Inhab construction uses the linear Independent map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L35-L57

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K V M ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M] [Fintype ι]
  {σ : K →+* ℂ} (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V)

theorem GlobalTheory.Mem.DivInhab.linearIndependent_map (h : LinearIndependent ℂ (fun i => e (b i))) {κ : Type} [Fintype κ] {z : κ → V}
    (hz : LinearIndependent K z) : LinearIndependent ℂ (fun j => e (z j)) := by sorry
