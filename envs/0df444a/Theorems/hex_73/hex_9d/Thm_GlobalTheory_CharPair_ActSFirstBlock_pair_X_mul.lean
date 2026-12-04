-- Prove2me | Theorems.hex_73.hex_9d.Thm_GlobalTheory_CharPair_ActSFirstBlock_pair_X_mul
-- name    : GlobalTheory.CharPair.ActSFirstBlock.pair_X_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:24.176968+00:00
-- url     : https://prove2.me/theorems/739d49c9-ae7c-5764-ba98-04f385341f39
-- title:
--   Act SFirst Block: pair X mul
-- statement:
--   The Act SFirst Block construction uses the pair X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L29-L31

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

theorem GlobalTheory.CharPair.ActSFirstBlock.pair_X_mul {σ : Type} [Fintype σ] (A B : MvPolynomial σ ℂ) (v : σ) :
    pair (X v * A) B = pair A (pderiv v B) := by sorry
