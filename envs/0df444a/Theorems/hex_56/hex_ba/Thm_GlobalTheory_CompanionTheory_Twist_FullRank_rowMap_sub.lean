-- Prove2me | Theorems.hex_56.hex_ba.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_rowMap_sub
-- name    : GlobalTheory.CompanionTheory.Twist.FullRank.rowMap_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:00.760805+00:00
-- url     : https://prove2.me/theorems/56ba3010-de34-4792-ae72-b6a34d143f9f
-- title:
--   Full Rank: row Map sub
-- statement:
--   The Full Rank construction uses the row Map sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean#L61-L67

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}

theorem GlobalTheory.CompanionTheory.Twist.FullRank.rowMap_sub (ε : ι → E →+* ℂ) (A : ι → Matrix (Fin a) (Fin a) ℂ) (v w : Fin a → E) :
    rowMap ε A (v - w) = rowMap ε A v - rowMap ε A w := by sorry
