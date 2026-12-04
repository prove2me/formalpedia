-- Prove2me | Theorems.hex_9e.hex_fc.Thm_GlobalTheory_CompanionTheory_HCSide_CentreNone_half_props
-- name    : GlobalTheory.CompanionTheory.HCSide.CentreNone.half_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:56:20.046271+00:00
-- url     : https://prove2.me/theorems/9efc80e3-ef8e-5760-97b6-2c8782ac2539
-- title:
--   Centre None: half props
-- statement:
--   The Centre None construction uses the half props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean#L16-L39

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

theorem GlobalTheory.CompanionTheory.HCSide.CentreNone.half_props {C J : Matrix (Fin n) (Fin n) ℂ} (hh : Cᴴ = C) (hi : C * C = C) (hJ : J * C = C * J)
    (hJJ : J * J = 1) (hJh : Jᴴ = J) {t : ℂ} (ht : t * t = 1) (hs : star t = t) :
    ((1 / 2 : ℂ) • (C * (1 + t • J)))ᴴ = (1 / 2 : ℂ) • (C * (1 + t • J)) ∧
      (1 / 2 : ℂ) • (C * (1 + t • J)) * ((1 / 2 : ℂ) • (C * (1 + t • J))) = (1 / 2 : ℂ) • (C * (1 + t • J)) ∧
      J * ((1 / 2 : ℂ) • (C * (1 + t • J))) = t • ((1 / 2 : ℂ) • (C * (1 + t • J))) := by sorry
