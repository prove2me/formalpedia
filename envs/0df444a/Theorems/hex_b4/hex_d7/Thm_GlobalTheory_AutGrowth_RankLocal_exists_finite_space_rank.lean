-- Prove2me | Theorems.hex_b4.hex_d7.Thm_GlobalTheory_AutGrowth_RankLocal_exists_finite_space_rank
-- name    : GlobalTheory.AutGrowth.RankLocal.exists_finite_space_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T04:52:01.976536+00:00
-- url     : https://prove2.me/theorems/b4d7aca7-505e-545f-b95b-4b147847a879
-- title:
--   Rank Local: exists finite space rank
-- statement:
--   The Rank Local construction uses the exists finite space rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLTameOfFinitenessAtRank.lean#L150-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLTameOfFinitenessAtRank.lean#L150-L162

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_fd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGrowthOfFinite
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessAutomorphicGLOfEigen
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLTameOfFinitenessAtRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology GlobalTheory.HCF
open GlobalTheory GlobalTheory.AutGrowth GlobalTheory.AutGrowth.RankLocal
open GlobalTheory.AutGrowth.KilledFin GlobalTheory.AutGrowth.SmoothFinite
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.AutGrowth.RankLocal.exists_finite_space_rank (h : ∀ (L' : Subgroup (GL (Fin a) (Af E))), IsOpen (L' : Set (GL (Fin a) (Af E))) →
      ∀ W' : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W' →
      ∀ X' : Set (Module.End ℂ (Sm E a) → ℂ), X'.Finite → ∀ N' : ℕ,
        FiniteDimensional ℂ (Submodule.span ℂ (GlobalTheory.HCF.formsGL E a L' W' X' N')))
    (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] (φ : Sm E a) (hφ : IsAutForm φ) :
    ∃ V : Submodule ℂ (Sm E a), FiniteDimensional ℂ V ∧ V ≤ tame E a ∧ ∀ α, IsTest (invSet E a) α → KInv α →
      ∃ h : smoothing ν α φ.1 ∈ Sm E a, (⟨smoothing ν α φ.1, h⟩ : Sm E a) ∈ V := by sorry
