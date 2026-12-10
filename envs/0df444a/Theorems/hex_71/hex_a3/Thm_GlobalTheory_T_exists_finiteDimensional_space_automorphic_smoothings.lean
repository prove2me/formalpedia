-- Prove2me | Theorems.hex_71.hex_a3.Thm_GlobalTheory_T_exists_finiteDimensional_space_automorphic_smoothings
-- name    : GlobalTheory.T.exists_finiteDimensional_space_automorphic_smoothings
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:01:37.486253+00:00
-- url     : https://prove2.me/theorems/71a324da-c941-56b1-81fd-9e67620dc409
-- title:
--   T: exists finite Dimensional space automorphic smoothings
-- statement:
--   The T construction uses the exists finite Dimensional space automorphic smoothings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensionalSpaceAutomorphicSmoothingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensionalSpaceAutomorphicSmoothingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalSpaceAutomorphicSmoothing
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_b1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalSpaceAutomorphicSmoothingStatement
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

theorem GlobalTheory.T.exists_finiteDimensional_space_automorphic_smoothings : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] (φ : Sm E a), IsAutForm φ → ∃ V : Submodule ℂ (Sm E a), FiniteDimensional ℂ V ∧ V ≤ tame E a ∧ ∀ α, IsTest (invSet E a) α → KInv α → ∃ h : smoothing ν α φ.1 ∈ Sm E a, (⟨smoothing ν α φ.1, h⟩ : Sm E a) ∈ V := by sorry
