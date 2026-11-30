-- Prove2me | Theorems.hex_8b.hex_8d.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_Te_mul_H
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.Te_mul_H
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:33.924401+00:00
-- url     : https://prove2.me/theorems/8b8dc3f3-bf61-4dd5-b9b5-c2f6df049146
-- title:
--   Kernel Terms Invariant Lemmas: Te mul H
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the Te mul H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L167-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L167-L180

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

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.Te_mul_H (a : ι → Gf) (hG : D.Good a) (γ : GL (Fin 2) F) (x : Gf) (h : D.H) :
    D.Te a γ (x * h) = D.Te a γ x := by sorry
