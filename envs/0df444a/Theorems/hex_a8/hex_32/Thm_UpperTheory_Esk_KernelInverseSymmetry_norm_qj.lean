-- Prove2me | Theorems.hex_a8.hex_32.Thm_UpperTheory_Esk_KernelInverseSymmetry_norm_qj
-- name    : UpperTheory.Esk.KernelInverseSymmetry.norm_qj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:05:16.661411+00:00
-- url     : https://prove2.me/theorems/a83244d1-a187-4423-9165-17264ab47845
-- title:
--   Kernel Inverse Symmetry: norm qj
-- statement:
--   The Kernel Inverse Symmetry construction uses the norm qj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean#L32-L39

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelInverseSymmetry.norm_qj (hB : B1b) (k : ℕ) (hk : 1 ≤ k) (g : GL (Fin 2) ℝ) (z w : P) :
    ‖q1 k z (g • w)‖ * ‖j1 k g w‖ * |z.1.im| ^ ((k : ℝ) / 2) =
      ((k : ℝ) - 1) / (4 * Real.pi) * kap z (g • w) ^ ((k : ℝ) / 2) * |w.1.im| ^ ((k : ℝ) / 2) := by sorry
