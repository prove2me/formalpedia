-- Prove2me | Theorems.hex_61.hex_cc.Thm_GlobalTheory_Div_exists_algHom_quotient_minimalPrime_injective
-- name    : GlobalTheory.Div.exists_algHom_quotient_minimalPrime_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:25.151665+00:00
-- url     : https://prove2.me/theorems/61cc934f-8420-42df-8a2b-5f98ae432c81
-- title:
--   Div: exists alg Hom quotient minimal Prime injective
-- statement:
--   The Div construction uses the exists alg Hom quotient minimal Prime injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectiveEmbeddingMinimalPrime.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectiveEmbeddingMinimalPrime.lean#L6-L42

import Mathlib
import Definitions.hex_2a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveEmbeddingMinimalPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Div

theorem GlobalTheory.Div.exists_algHom_quotient_minimalPrime_injective (R K : Type) [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K] [Algebra R K] [IsFractionRing R K] (D : Type) [CommRing D] [Algebra R D] [Module.Flat R D] [Algebra.IsAlgebraic R D] (P : Ideal D) (hP : P ∈ minimalPrimes D) : ∃ em : D ⧸ P →ₐ[R] K, Function.Injective em := by sorry
