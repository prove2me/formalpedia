-- Prove2me | Theorems.hex_b1.hex_13.Thm_GlobalTheory_TrueChars_psiK_one
-- name    : GlobalTheory.TrueChars.psiK_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:09.039397+00:00
-- url     : https://prove2.me/theorems/b11365ef-3604-56e2-88ce-57f7e26dccc0
-- title:
--   True Chars: psi K one
-- statement:
--   The True Chars construction uses the psi K one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean#L78-L85

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {K : Type} [Field K] (σ : K →+* ℂ) {p : ℕ} (hp : p.Prime)
  (hr : ∀ z : ℂ, z ^ (p * (p - 1)) = 1 → ∃ y, σ y = z)

theorem GlobalTheory.TrueChars.psiK_one : psiK σ hp hr 1 ≠ 1 := by sorry
