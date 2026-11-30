-- Prove2me | Theorems.hex_4a.hex_62.Thm_GlobalTheory_FlagFrame_form_gsVec_single
-- name    : GlobalTheory.FlagFrame.form_gsVec_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:10.62406+00:00
-- url     : https://prove2.me/theorems/4a626fe2-6b93-5c89-844b-3aaf903bd3dd
-- title:
--   Flag Frame: form gs Vec single
-- statement:
--   The Flag Frame construction uses the form gs Vec single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L58-L62

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}

theorem GlobalTheory.FlagFrame.form_gsVec_single {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) {i j : Fin n}
    (hj : j < i) : form K (gsVec K i) (Pi.single j 1) = 0 := by sorry
