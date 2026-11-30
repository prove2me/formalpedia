-- Prove2me | Theorems.hex_ad.hex_38.Thm_GlobalTheory_FlagFrame_form_gsVec_self
-- name    : GlobalTheory.FlagFrame.form_gsVec_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:15.203915+00:00
-- url     : https://prove2.me/theorems/ad38a4f4-f3f9-5562-b3cd-bbd4d689dfb7
-- title:
--   Flag Frame: form gs Vec self
-- statement:
--   The Flag Frame construction uses the form gs Vec self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L45-L48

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

theorem GlobalTheory.FlagFrame.form_gsVec_self {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) (i : Fin n) :
    form K (gsVec K i) (gsVec K i) = gradedGram K i () () := by sorry
