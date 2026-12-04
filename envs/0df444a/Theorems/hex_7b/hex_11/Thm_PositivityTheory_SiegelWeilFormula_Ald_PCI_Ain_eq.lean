-- Prove2me | Theorems.hex_7b.hex_11.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_Ain_eq
-- name    : PositivityTheory.SiegelWeilFormula.Ald.PCI.Ain_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:34:47.534877+00:00
-- url     : https://prove2.me/theorems/7b113f0a-c8b5-5dbf-8ae4-2952a347f349
-- title:
--   PCI: Ain eq
-- statement:
--   The PCI construction uses the Ain eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ContinuousAinApply.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ContinuousAinApply.lean#L20-L21

import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
import Definitions.hex_d6.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ContinuousAinApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff LineDeriv
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']

theorem PositivityTheory.SiegelWeilFormula.Ald.PCI.Ain_eq (s : ℝ) (x : κ' ⊕ κ'' → W) : Ain s x = Ain 0 x + s • inr2 (x ∘ Sum.inr) := by sorry
