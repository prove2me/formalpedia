-- Prove2me | Theorems.hex_c3.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_arch_part
-- name    : PositivityTheory.SiegelWeilFormula.Ald.PCI.arch_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:37.139639+00:00
-- url     : https://prove2.me/theorems/c39c3ad3-96c7-5954-a97e-b5c2d06a98bd
-- title:
--   PCI: arch part
-- statement:
--   The PCI construction uses the arch part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/KillsLinearMul.lean#L86-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/KillsLinearMul.lean#L86-L109

import Definitions.hex_d6.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ContinuousAinApply
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Definitions.hex_df.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_KillsLinearMul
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
open scoped ContDiff
open MeasureTheory Set Filter Topology Complex
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']

theorem PositivityTheory.SiegelWeilFormula.Ald.PCI.arch_part (T : SchwartzMap (κ' ⊕ κ'' → W) ℂ →L[ℂ] ℂ)
    (hT : ∀ (L : (κ'' → W) →L[ℝ] ℝ) (f f' : SchwartzMap (κ' ⊕ κ'' → W) ℂ),
      (∀ x, f' x = Complex.exp (Complex.I * (L (x ∘ Sum.inr) : ℂ)) * f x) → T f' = T f)
    (f : SchwartzMap (κ' ⊕ κ'' → W) ℂ) (hf : ∀ x : κ' ⊕ κ'' → W, x ∘ Sum.inr = 0 → f x = 0) : T f = 0 := by sorry
