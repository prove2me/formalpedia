-- Prove2me | Theorems.hex_66.hex_d0.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_cont_qJ
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.cont_qJ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:41.353826+00:00
-- url     : https://prove2.me/theorems/66d005eb-7ea9-41c7-8505-d43a8e12c54c
-- title:
--   Kernel Terms Invariant Lemmas: cont q J
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the cont q J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L224-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L224-L238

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

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.cont_qJ (hA : B1a) (hB : B1b) (k : I → ℕ) (g : GL (Fin 2) F) :
    Continuous fun z : X I => qq k z (D.act g z) * D.J k g z := by sorry
