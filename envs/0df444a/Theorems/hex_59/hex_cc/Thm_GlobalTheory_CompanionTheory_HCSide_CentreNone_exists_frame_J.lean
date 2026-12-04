-- Prove2me | Theorems.hex_59.hex_cc.Thm_GlobalTheory_CompanionTheory_HCSide_CentreNone_exists_frame_J
-- name    : GlobalTheory.CompanionTheory.HCSide.CentreNone.exists_frame_J
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:56:07.482889+00:00
-- url     : https://prove2.me/theorems/59ccc819-2aa1-5f02-a724-367d46dc47df
-- title:
--   Centre None: exists frame J
-- statement:
--   The Centre None construction uses the exists frame J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean#L41-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean#L41-L95

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_MulExpOfMulEqZero
import Definitions.hex_c7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ScalarOnComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCSS GlobalTheory.CompanionTheory.HCSide
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCSide GlobalTheory.CompanionTheory.HCSide.CentreNone
variable {n a : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.HCSide.CentreNone.exists_frame_J {C : Matrix (Fin n) (Fin n) ℂ} (hh : Cᴴ = C) (hi : C * C = C)
    (hJ : Jm ε * C = C * Jm ε) :
    ∃ (m : ℕ) (ε' : Fin m → Bool) (B : Matrix (Fin n) (Fin m) ℂ),
      Bᴴ * B = 1 ∧ B * Bᴴ = C ∧ Jm ε * B = B * Jm ε' := by sorry
