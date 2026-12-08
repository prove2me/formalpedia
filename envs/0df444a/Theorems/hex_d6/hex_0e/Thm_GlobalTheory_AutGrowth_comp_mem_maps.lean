-- Prove2me | Theorems.hex_d6.hex_0e.Thm_GlobalTheory_AutGrowth_comp_mem_maps
-- name    : GlobalTheory.AutGrowth.comp_mem_maps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:12:00.437076+00:00
-- url     : https://prove2.me/theorems/d60ef792-df90-5b4f-a255-fb0c53066d6a
-- title:
--   Aut Growth: comp mem maps
-- statement:
--   The Aut Growth construction uses the comp mem maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreCompMemKinfEquivariantAutomorphicMaps.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreCompMemKinfEquivariantAutomorphicMaps.lean#L48-L57

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_f5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRep
import Definitions.hex_77.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.AutGrowth.comp_mem_maps : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (L : Subgroup (GL (Fin a) (Af E))) (W : Submodule ℂ (Sm E a)) (hW : ∀ k, ∀ w ∈ W, cptRep E a k w ∈ W)
    (T : W →ₗ[ℂ] Sm E a), T ∈ maps L W hW → ∀ z ∈ Zalg E a, z ∘ₗ T ∈ maps L W hW := by sorry
