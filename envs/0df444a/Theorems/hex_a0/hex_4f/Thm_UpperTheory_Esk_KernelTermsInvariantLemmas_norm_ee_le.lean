-- Prove2me | Theorems.hex_a0.hex_4f.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_norm_ee_le
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.norm_ee_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:13.578253+00:00
-- url     : https://prove2.me/theorems/a04fd4b3-7a44-4ac1-810e-c256a2e4196b
-- title:
--   Kernel Terms Invariant Lemmas: norm ee le
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the norm ee le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L104-L108

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.norm_ee_le (hx : D.Ax) (u : Gf) : ‖D.ee u‖ ≤ 1 := by sorry
