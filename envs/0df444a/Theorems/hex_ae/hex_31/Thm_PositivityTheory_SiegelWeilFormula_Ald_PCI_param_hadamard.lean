-- Prove2me | Theorems.hex_ae.hex_31.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_param_hadamard
-- name    : PositivityTheory.SiegelWeilFormula.Ald.PCI.param_hadamard
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:07:08.163791+00:00
-- url     : https://prove2.me/theorems/ae3166e7-93a3-5427-bee1-dd9421e982f2
-- title:
--   PCI: param hadamard
-- statement:
--   The PCI construction uses the param hadamard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ContinuousAinApply.lean#L53-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ContinuousAinApply.lean#L53-L132

import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
import Definitions.hex_d6.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ContinuousAinApply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.SiegelWeilFormula.Ald.PCI.param_hadamard (f : SchwartzMap (κ' ⊕ κ'' → W) ℂ) (hf : ∀ x : κ' ⊕ κ'' → W, x ∘ Sum.inr = 0 → f x = 0) :
    ∃ (n : ℕ) (L : Fin n → (κ'' → W) →L[ℝ] ℝ) (hh gg : Fin n → SchwartzMap (κ' ⊕ κ'' → W) ℂ),
      (∀ i x, gg i x = (L i (x ∘ Sum.inr) : ℂ) * hh i x) ∧ ∀ x, f x = ∑ i, gg i x := by sorry
