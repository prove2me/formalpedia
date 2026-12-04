-- Prove2me | Theorems.hex_b2.hex_14.Thm_GlobalTheory_CharPair_ActSFirstBlock_omE_neg
-- name    : GlobalTheory.CharPair.ActSFirstBlock.omE_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:24.523351+00:00
-- url     : https://prove2.me/theorems/b214727d-129e-50a8-990e-963014832dd7
-- title:
--   Act SFirst Block: om E neg
-- statement:
--   The Act SFirst Block construction uses the om E neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L33-L44

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_72.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlock
import Theorems.hex_ee.hex_41.Thm_Formalism_BasicNotions_TH_omE_neg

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

theorem GlobalTheory.CharPair.ActSFirstBlock.omE_neg {p q r s : ℕ} (u v : Ln p q r s) (hu : linePos u = false) (hv : linePos v = false)
    (F : Pol p q r s) :
    omE u v F = -(X v * pderiv u F) - (if u = v then (1 / 2 : ℂ) else 0) • F := by sorry
