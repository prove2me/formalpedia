-- Prove2me | Theorems.hex_86.hex_f0.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_PCI_contDiff___966dfe52906f
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_PCI_contDiff___966dfe52906f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:20.030411+00:00
-- url     : https://prove2.me/theorems/86f00394-42c3-53d5-b0ea-1ec8bffbcd49
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald PCI cont Diff   966dfe52906f: P2 M Positivity Theory Siegel Weil Formula Ald PCI cont Diff   966dfe52906f
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald PCI cont Diff   966dfe52906f construction uses the P2 M Positivity Theory Siegel Weil Formula Ald PCI cont Diff   966dfe52906f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormIteratedFDerivBLe.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormIteratedFDerivBLe.lean#L13-L15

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

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_PCI_contDiff___966dfe52906f (h : SchwartzMap (κ' ⊕ κ'' → W) ℂ) :
    ContDiff ℝ ∞ (fun p : (κ' ⊕ κ'' → W) × ℝ => h (Ain p.2 p.1)) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«PCI».«contDiff_Θ» := P2M_PositivityTheory_SiegelWeilFormula_Ald_PCI_contDiff___966dfe52906f
