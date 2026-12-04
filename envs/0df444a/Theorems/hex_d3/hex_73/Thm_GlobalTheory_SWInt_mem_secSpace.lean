-- Prove2me | Theorems.hex_d3.hex_73.Thm_GlobalTheory_SWInt_mem_secSpace
-- name    : GlobalTheory.SWInt.mem_secSpace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:32.581483+00:00
-- url     : https://prove2.me/theorems/d3733fa3-95be-5dee-9e4a-4bc736701f81
-- title:
--   SWInt: mem sec Space
-- statement:
--   The SWInt construction uses the mem sec Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsotropicComplGram.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsotropicComplGram.lean#L199-L202

import Mathlib
import Definitions.hex_61.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRangeOfSteps
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWInt
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ}
variable {JV : Matrix (Fin m) (Fin m) E} {κ : Type} (om : UA σ JV × UA σ J₂ →* Module.End ℂ ((κ → AF F) → ℂ))
  (K : Subgroup (UA σ J₂))
variable [Fintype κ]
variable {om K}
omit [NumberField E]

theorem GlobalTheory.SWInt.mem_secSpace {f : UA σ J₂ → ℂ} : f ∈ secSpace om K ↔
    ∃ Φ ∈ schA F κ, FiniteDimensional ℂ (Submodule.span ℂ {Ψ | ∃ k ∈ K, Ψ = om (1, k) Φ}) ∧
      f = fun g => om (1, g) Φ 0 := by sorry
