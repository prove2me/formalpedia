-- Prove2me | Theorems.hex_a0.hex_0b.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_norm_Te_le
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.norm_Te_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:05:54.536041+00:00
-- url     : https://prove2.me/theorems/a00b5d8f-ffa0-5a01-8e63-ea646d0d4185
-- title:
--   Kernel Terms Invariant Lemmas: norm Te le
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the norm Te le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L110-L114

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

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.norm_Te_le (hx : D.Ax) (a : ι → Gf) (γ : GL (Fin 2) F) (x : Gf) : ‖D.Te a γ x‖ ≤ Fintype.card ι := by sorry
