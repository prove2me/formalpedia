-- Prove2me | Theorems.hex_b1.hex_86.Thm_GlobalTheory_T_centre_comp_mem_kinfEquivariantAutomorphicMaps
-- name    : GlobalTheory.T.centre_comp_mem_kinfEquivariantAutomorphicMaps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:48:51.752328+00:00
-- url     : https://prove2.me/theorems/b186408d-fa91-5c4b-9fa2-9104b4e98742
-- title:
--   T: centre comp mem kinf Equivariant Automorphic Maps
-- statement:
--   The T construction uses the centre comp mem kinf Equivariant Automorphic Maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreCompMemKinfEquivariantAutomorphicMapsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreCompMemKinfEquivariantAutomorphicMapsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_77.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMaps
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMapsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.centre_comp_mem_kinfEquivariantAutomorphicMaps : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))) (W : Submodule ℂ (Sm E a)) (hW : ∀ k, ∀ w ∈ W, cptRep E a k w ∈ W) (T : W →ₗ[ℂ] Sm E a), T ∈ maps L W hW → ∀ z ∈ Zalg E a, z ∘ₗ T ∈ maps L W hW := by sorry
