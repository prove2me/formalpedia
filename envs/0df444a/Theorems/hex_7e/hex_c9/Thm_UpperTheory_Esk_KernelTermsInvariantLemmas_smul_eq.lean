-- Prove2me | Theorems.hex_7e.hex_c9.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_smul_eq
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.smul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:07:31.471908+00:00
-- url     : https://prove2.me/theorems/7ec992be-4599-4493-a58c-e044e4fd7fc6
-- title:
--   Kernel Terms Invariant Lemmas: smul eq
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L248-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L248-L253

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

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.smul_eq (γ : PG F) (y : D.Om) : γ • y = ((D.j γ.out * D.rep y : Gf) : Gf ⧸ D.H) := by sorry
