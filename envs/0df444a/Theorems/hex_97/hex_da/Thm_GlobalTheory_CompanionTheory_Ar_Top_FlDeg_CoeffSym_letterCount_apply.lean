-- Prove2me | Theorems.hex_97.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_CoeffSym_letterCount_apply
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.letterCount_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:02:58.832989+00:00
-- url     : https://prove2.me/theorems/97da6b3e-48b8-5c2c-849c-8b31ef1eccab
-- title:
--   Coeff Sym: letter Count apply
-- statement:
--   The Coeff Sym construction uses the letter Count apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean#L15-L16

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

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym.letterCount_apply (w : Fin n → σ) (p : σ) :
    letterCount w p = (univ.filter fun r => w r = p).card := by sorry
