-- Prove2me | Theorems.hex_9d.hex_eb.Thm_GlobalTheory_IrredSB_cover
-- name    : GlobalTheory.IrredSB.cover
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T17:20:13.234323+00:00
-- url     : https://prove2.me/theorems/9debd709-fcc0-4877-8e70-aa692e7d3e7f
-- title:
--   Irred SB: cover
-- statement:
--   The Irred SB construction uses the cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchwartzBruhatMatrixTranslationModulationIrreduc.lean#L212-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchwartzBruhatMatrixTranslationModulationIrreduc.lean#L212-L223

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_a6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNeZeroOfEventually
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixIntegersModNatFinite
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixIntegralOfAddCharTraceDual
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel GlobalTheory.SplitWeil Matrix
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.IrredSB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' : Type} [Fintype Y] [Fintype Y']

theorem GlobalTheory.IrredSB.cover [CharZero k] {a N : ℕ} (ha : 0 < a) (hN : 0 < N) :
    ∃ P : Finset (Matrix Y Y' k), ∀ t : Matrix Y Y' k, (∀ r q, (a • t) r q ∈ 𝒪[k]) →
      ∃ p ∈ P, ∃ u ∈ lat k Y Y' N, t = p + u := by sorry
