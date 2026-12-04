-- Prove2me | Theorems.hex_a3.hex_e1.Thm_GlobalTheory_CompanionTheory_HCSide_CentreNone_blkC_props
-- name    : GlobalTheory.CompanionTheory.HCSide.CentreNone.blkC_props
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:05:03.024+00:00
-- url     : https://prove2.me/theorems/a3e1e8d9-79fb-5085-bcbb-528f68c988a4
-- title:
--   Centre None: blk C props
-- statement:
--   The Centre None construction uses the blk C props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean#L97-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean#L97-L120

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

theorem GlobalTheory.CompanionTheory.HCSide.CentreNone.blkC_props {P J : Matrix (Fin n) (Fin n) ℂ} (hP : Pᴴ = P) (hPP : P * P = P) (hJ : Jᴴ = J)
    (hJJ : J * J = 1) (h : P * J * P = 0) :
    (1 - P - J * P * J)ᴴ = 1 - P - J * P * J ∧
      (1 - P - J * P * J) * (1 - P - J * P * J) = 1 - P - J * P * J ∧
      J * (1 - P - J * P * J) = (1 - P - J * P * J) * J := by sorry
