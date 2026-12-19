-- Prove2me | Theorems.hex_a4.hex_66.Thm_UpperTheory_Esk_ArchimedeanEmbeddingLemmas_at_point
-- name    : UpperTheory.Esk.ArchimedeanEmbeddingLemmas.at_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:02:50.364261+00:00
-- url     : https://prove2.me/theorems/a4660b16-d67f-53a8-9dae-c45d19606b56
-- title:
--   Archimedean Embedding Lemmas: at point
-- statement:
--   The Archimedean Embedding Lemmas construction uses the at point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/EmbeddedArchimedeanIdentityEqOne.lean#L87-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/EmbeddedArchimedeanIdentityEqOne.lean#L87-L210

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_76.hex_11.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_EmbeddedArchimedeanIdentityEqOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc Topology
open scoped Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ArchimedeanEmbeddingLemmas
open UpperTheory.Esk
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.ArchimedeanEmbeddingLemmas.at_point (hB : B1b) (k : InfinitePlace F → ℕ) (f : X (InfinitePlace F) × GF F → ℂ) (φ : GA F 2 → ℂ)
    (hφ : φ ∈ TR.Sm F 2) (hhol : ∀ x, SepHol fun z => f (z, x)) (hrel : Rel k f φ) (v : InfinitePlace F) (G : GA F 2) :
    ∃ F0 F' : ℂ, φ G = F0 ∧ ∀ y : Fin 2 → Fin 2 → ℝ, TR.lieD (iv v y) φ G =
      (k v : ℂ) / 2 * (y 0 0 + y 1 1) * F0 - k v * (y 1 0 * Complex.I + y 1 1) * F0 +
        (y 0 0 * Complex.I + y 0 1 + y 1 0 - y 1 1 * Complex.I) * F' := by sorry
