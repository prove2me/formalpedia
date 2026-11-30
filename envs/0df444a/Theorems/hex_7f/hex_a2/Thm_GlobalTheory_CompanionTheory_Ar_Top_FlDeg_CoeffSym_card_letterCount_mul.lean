-- Prove2me | Theorems.hex_7f.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_card_letterCount_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.card_letterCount_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:05:56.642173+00:00
-- url     : https://prove2.me/theorems/7fa25a18-19f9-5d39-adaf-f344a47e16f0
-- title:
--   Coeff Sym: card letter Count mul
-- statement:
--   The Coeff Sym construction uses the card letter Count mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L40-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L40-L68

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SymmetricFormPolynomialCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym
open MvPolynomial Finset
variable {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.card_letterCount_mul (w₀ : Fin n → σ) :
    (univ.filter fun w : Fin n → σ => letterCount w = letterCount w₀).card *
      ∏ p, (letterCount w₀ p).factorial = n.factorial := by sorry
