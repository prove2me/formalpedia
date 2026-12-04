-- Prove2me | Theorems.hex_4d.hex_13.Thm_GlobalTheory_JointHarm_MultiOp_core
-- name    : GlobalTheory.JointHarm.MultiOp.core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:44:34.793936+00:00
-- url     : https://prove2.me/theorems/4d13b75c-6859-5780-99ad-3602307abefa
-- title:
--   Multi Op: core
-- statement:
--   The Multi Op construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicFamilyLowLieAction.lean#L125-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicFamilyLowLieAction.lean#L125-L189

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOperatorLowestWeightHolomorphicKTypeStatement
import Definitions.hex_25.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectorsStatement
import Definitions.hex_23.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFamilyLowLieAction
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MultiOp
variable {n : ℕ}
variable {ι : Type} {P : Type} [AddCommGroup P] [Module ℂ P] {ε : ι → Fin n → Bool}

theorem GlobalTheory.JointHarm.MultiOp.core [Fintype ι] {B : P →ₗ⋆[ℂ] P →ₗ[ℂ] ℂ} {ϖ : (ι → Matrix (Fin n) (Fin n) ℂ) → Module.End ℂ P}
    (h : IsHolFam ε B ϖ) {L : ι → Type} [∀ i, AddCommGroup (L i)] [∀ i, Module ℂ (L i)]
    (U : ∀ i, L i →ₗ[ℂ] Module.End ℂ P)
    (hU : ∀ i a, U i a ∈ Submodule.span ℂ ((fun g => ϖ (Pi.mulSingle i g)) '' Formalism.REAL.Kset (ε i))) :
    ∃ m : (⨂[ℂ] i, L i) →ₗ[ℂ] Module.End ℂ P,
      (∀ A : Module.End ℂ P, (∀ k, (∀ τ, k τ ∈ Formalism.REAL.Kset (ε τ)) → Commute A (ϖ k)) → ∀ x, Commute A (m x)) ∧
      (∀ g : ι → Matrix (Fin n) (Fin n) ℂ, (∀ τ, g τ ∈ Formalism.REAL.Kset (ε τ)) → ∀ (v : ∀ i, L i) (y : P),
        (∀ τ, U τ (v τ) y = ϖ (Pi.mulSingle τ (g τ)) y) → m (PiTensorProduct.tprod ℂ v) y = ϖ g y) ∧
      ∀ (y : P) (τ : ι), ∀ k ∈ Formalism.REAL.Kset (ε τ), ∀ (v : ∀ i, L i) (u : L τ),
        U τ u y = ϖ (Pi.mulSingle τ k) (U τ (v τ) y) →
        m (PiTensorProduct.tprod ℂ (Function.update v τ u)) y =
          ϖ (Pi.mulSingle τ k) (m (PiTensorProduct.tprod ℂ v) y) := by sorry
