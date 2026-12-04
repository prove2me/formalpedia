-- Prove2me | Theorems.hex_4a.hex_5b.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_norm_iteratedFDeriv_B_le
-- name    : PositivityTheory.SiegelWeilFormula.Ald.PCI.norm_iteratedFDeriv_B_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:07:11.07333+00:00
-- url     : https://prove2.me/theorems/4a5b3b95-f9a0-518c-b5e6-d98191160366
-- title:
--   PCI: norm iterated FDeriv B le
-- statement:
--   The PCI construction uses the norm iterated FDeriv B le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormIteratedFDerivBLe.lean#L66-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormIteratedFDerivBLe.lean#L66-L82

import Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']

theorem PositivityTheory.SiegelWeilFormula.Ald.PCI.norm_iteratedFDeriv_B_le (β : (κ'' → W) → ℝ) (hβ : ContDiff ℝ ∞ β) (i : ℕ) (x : κ' ⊕ κ'' → W) :
    ‖iteratedFDeriv ℝ i (fun y : κ' ⊕ κ'' → W => (β (y ∘ Sum.inr) : ℂ)) x‖ ≤ ‖iteratedFDeriv ℝ i β (x ∘ Sum.inr)‖ := by sorry
