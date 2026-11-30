-- Prove2me | Theorems.hex_a6.hex_71.Thm_GlobalTheory_VertUnits_divConstAll_of_divConstLocal
-- name    : GlobalTheory.VertUnits.divConstAll_of_divConstLocal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:27.270891+00:00
-- url     : https://prove2.me/theorems/a671d265-8704-5287-8e37-1cba7e92bf22
-- title:
--   Vert Units: div Const All of div Const Local
-- statement:
--   The Vert Units construction uses the div Const All of div Const Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsAllPrimesOfClosedFibre.lean#L11-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsAllPrimesOfClosedFibre.lean#L11-L110

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsIntClosedLocalizationAndQuotient
import Definitions.hex_d5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsAllPrimesOfClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnits
open GlobalTheory.LocAcyc
open CategoryTheory

theorem GlobalTheory.VertUnits.divConstAll_of_divConstLocal : DivConstLocal → DivConstAll := by sorry
