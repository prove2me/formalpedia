-- Prove2me | Theorems.hex_96.hex_3b.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_norm_kt
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.norm_kt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:16:24.969259+00:00
-- url     : https://prove2.me/theorems/963b73b4-a83c-59de-846e-9492261f17fe
-- title:
--   Kernel Terms Invariant Lemmas: norm kt
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the norm kt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L208-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L208-L222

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

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.norm_kt (hx : D.Ax) (hB : B1b) (k : I → ℕ) (hk : ∀ v, 1 ≤ k v) (a : ι → Gf) (g : GL (Fin 2) F)
    (z : X I) (x : Gf) :
    ‖D.kt k a g z x‖ ≤ (Fintype.card ι * ∏ v, ((k v : ℝ) - 1) / (4 * Real.pi)) * Kap k z (D.act g z) := by sorry
