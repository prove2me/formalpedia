-- Prove2me | Theorems.hex_65.hex_66.Thm_UpperTheory_Esk_KernelLevelTransform_near_bd
-- name    : UpperTheory.Esk.KernelLevelTransform.near_bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:32:08.814845+00:00
-- url     : https://prove2.me/theorems/6566c278-7c47-43f7-8f01-c2fb7d67f0fe
-- title:
--   Kernel Level Transform: near bd
-- statement:
--   The Kernel Level Transform construction uses the near bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L255-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L255-L288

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

theorem UpperTheory.Esk.KernelLevelTransform.near_bd (hD : D.Ax) (hB : B1b) (hC : B1c) (hI : KapInt) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (y : D.Y) (x : Gf) (z₀ : X I) :
    ∃ U : Set (X I), IsOpen U ∧ z₀ ∈ U ∧ ∃ M : ℝ, ∀ z ∈ U, ∀ γ : PG F,
      ‖tm D k y.1 y.2 (z, x) γ.out‖ ≤ {δ : PG F | δ • y.1 = ((x : Gf) : Gf ⧸ D.H)}.indicator (fun δ => Kap k z₀ (D.act δ.out y.2)) γ * M := by sorry
