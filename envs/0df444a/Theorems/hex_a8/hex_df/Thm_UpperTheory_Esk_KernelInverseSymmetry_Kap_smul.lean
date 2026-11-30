-- Prove2me | Theorems.hex_a8.hex_df.Thm_UpperTheory_Esk_KernelInverseSymmetry_Kap_smul
-- name    : UpperTheory.Esk.KernelInverseSymmetry.Kap_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:05:18.091979+00:00
-- url     : https://prove2.me/theorems/a8df0623-1b7d-41cf-86b6-885fe4df13a7
-- title:
--   Kernel Inverse Symmetry: Kap smul
-- statement:
--   The Kernel Inverse Symmetry construction uses the Kap smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean#L47-L54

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

theorem UpperTheory.Esk.KernelInverseSymmetry.Kap_smul (hB : B1b) (k : I → ℕ) (δ : PG F) (z w : D.Xs) :
    Kap k (δ • z : D.Xs) (δ • w : D.Xs) = Kap k z w := by sorry
