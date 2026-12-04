-- Prove2me | Theorems.hex_b6.hex_dd.Thm_GlobalTheory_CharPair_ActSFirstBlock_pderiv_aeval
-- name    : GlobalTheory.CharPair.ActSFirstBlock.pderiv_aeval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:45:50.982161+00:00
-- url     : https://prove2.me/theorems/b6dd2da2-6331-5a19-adec-a032fcecd3b1
-- title:
--   Act SFirst Block: pderiv aeval
-- statement:
--   The Act SFirst Block construction uses the pderiv aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L46-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L46-L60

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_72.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.ActSFirstBlock
open GlobalTheory.DefLift.BilFischer

theorem GlobalTheory.CharPair.ActSFirstBlock.pderiv_aeval {σ τ : Type} [Fintype σ] (m : σ → MvPolynomial τ ℂ) (v : τ) (G : MvPolynomial σ ℂ) :
    pderiv v (aeval m G) = ∑ i, aeval m (pderiv i G) * pderiv v (m i) := by sorry
