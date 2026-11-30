-- Prove2me | Theorems.hex_d1.hex_43.Thm_GlobalTheory_OrbitFibre_finsum_sigma_iter
-- name    : GlobalTheory.OrbitFibre.finsum_sigma_iter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:05:38.825885+00:00
-- url     : https://prove2.me/theorems/d143f35a-6dd9-41b7-971d-ea4383a63870
-- title:
--   Orbit Fibre: finsum sigma iter
-- statement:
--   The Orbit Fibre construction uses the finsum sigma iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumOrbitFibreSwap.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumOrbitFibreSwap.lean#L9-L37

import Mathlib
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory
open GlobalTheory.OrbitFibre
open MulAction Function

theorem GlobalTheory.OrbitFibre.finsum_sigma_iter {ι : Type} {κ : ι → Type} (f : (Σ i, κ i) → ℂ)
    (hf : (support f).Finite) : ∑ᶠ p, f p = ∑ᶠ i, ∑ᶠ k, f ⟨i, k⟩ := by sorry
