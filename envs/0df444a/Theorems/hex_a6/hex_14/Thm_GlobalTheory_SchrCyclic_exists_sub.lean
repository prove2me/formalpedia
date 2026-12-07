-- Prove2me | Theorems.hex_a6.hex_14.Thm_GlobalTheory_SchrCyclic_exists_sub
-- name    : GlobalTheory.SchrCyclic.exists_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:37.304349+00:00
-- url     : https://prove2.me/theorems/a614987e-5fdc-55a3-8c1a-0e128d56bb99
-- title:
--   Schr Cyclic: exists sub
-- statement:
--   The Schr Cyclic construction uses the exists sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L222-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L222-L261

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_81.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanTranslatesOfNonzeroSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrCyclic
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SchrCyclic.exists_sub (ψ : AddChar (AF F) ℂ) (v : Pl F) {z : Fv F v} (hz : psiLoc ψ v z ≠ 1)
    (hzs : ∀ s : Fv F v, Valued.v s < Valued.v z → psiLoc ψ v s = 1) {κ : Type} [Fintype κ]
    {N : Set (κ → Fv F v)} (hN : N ∈ 𝓝 (0 : κ → Fv F v)) :
    ∃ U : AddSubgroup (κ → Fv F v), IsOpen (U : Set (κ → Fv F v)) ∧ (U : Set (κ → Fv F v)) ⊆ N ∧
      ∀ x ∉ U, ∃ t, (∀ u ∈ U, psiLoc ψ v (u ⬝ᵥ t) = 1) ∧ psiLoc ψ v (x ⬝ᵥ t) ≠ 1 := by sorry
