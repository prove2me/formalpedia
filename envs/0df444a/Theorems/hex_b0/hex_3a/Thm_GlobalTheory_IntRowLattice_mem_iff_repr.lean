-- Prove2me | Theorems.hex_b0.hex_3a.Thm_GlobalTheory_IntRowLattice_mem_iff_repr
-- name    : GlobalTheory.IntRowLattice.mem_iff_repr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:52.409074+00:00
-- url     : https://prove2.me/theorems/b03ad3ce-6162-4aa5-a3c6-29b654ab264e
-- title:
--   Int Row Lattice: mem iff repr
-- statement:
--   The Int Row Lattice construction uses the mem iff repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean#L55-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean#L55-L77

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IntRowLattice.mem_iff_repr {d : ℕ} (L : Submodule 𝒪[k] (Fin d → k)) [L.IsLattice k]
    (b : Module.Basis (Fin d) 𝒪[k] L) (y : Fin d → k) :
    y ∈ L ↔ ∀ j, (b.extendOfIsLattice k).repr y j ∈ 𝒪[k] := by sorry
