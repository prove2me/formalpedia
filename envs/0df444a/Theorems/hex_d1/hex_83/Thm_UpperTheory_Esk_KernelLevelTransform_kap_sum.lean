-- Prove2me | Theorems.hex_d1.hex_83.Thm_UpperTheory_Esk_KernelLevelTransform_kap_sum
-- name    : UpperTheory.Esk.KernelLevelTransform.kap_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:53.430631+00:00
-- url     : https://prove2.me/theorems/d183ce98-48f5-41c6-9fb4-e080aa8aea17
-- title:
--   Kernel Level Transform: kap sum
-- statement:
--   The Kernel Level Transform construction uses the kap sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L193-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L193-L218

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelLevelTransform.kap_sum (hD : D.Ax) (hC : B1c) (hS : KapSum) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (y : D.Y) :
    ∃ C : ℝ, ∀ (ω' : D.Om) (z : X I),
      Summable ({δ : PG F | δ • y.1 = ω'}.indicator fun δ => Kap k z (D.act δ.out y.2)) ∧
      ∑' δ, {δ : PG F | δ • y.1 = ω'}.indicator (fun δ => Kap k z (D.act δ.out y.2)) δ ≤ C := by sorry
