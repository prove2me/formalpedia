-- Prove2me | Theorems.hex_cf.hex_e5.Thm_GlobalTheory_SubIdxCount_hc_zero_right
-- name    : GlobalTheory.SubIdxCount.hc_zero_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:15:00.960684+00:00
-- url     : https://prove2.me/theorems/cfe5b39b-1fbb-5ed5-a54d-b89f023ea543
-- title:
--   Sub Idx Count: hc zero right
-- statement:
--   The Sub Idx Count construction uses the hc zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean#L16-L19

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_f8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorAlternatingSeriesIdentityStatement
import Definitions.hex_d3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementarySublatticesOfIndexDegreesQBinomialStatement
import Definitions.hex_f7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NcardSublatticesOfIndexPrimePowerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatHecke
open GlobalTheory GlobalTheory.SubIdxCount

theorem GlobalTheory.SubIdxCount.hc_zero_right (q r : ℕ) : hc q r 0 = 1 := by sorry
