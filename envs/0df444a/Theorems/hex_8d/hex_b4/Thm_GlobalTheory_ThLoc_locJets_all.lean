-- Prove2me | Theorems.hex_8d.hex_b4.Thm_GlobalTheory_ThLoc_locJets_all
-- name    : GlobalTheory.ThLoc.locJets_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:31.449984+00:00
-- url     : https://prove2.me/theorems/8db47a17-5e13-5806-bc98-ed6e7fc4e073
-- title:
--   Th Loc: loc Jets all
-- statement:
--   The Th Loc construction uses the loc Jets all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocJetsAll.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocJetsAll.lean#L6-L9

import Mathlib
import Definitions.hex_c1.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FourthPowerTheta
import Definitions.hex_59.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocJetsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThLoc

theorem GlobalTheory.ThLoc.locJets_all :
    Formalism.L2.Th1.GD.IntOpLoc ∧ Formalism.L2.Th1.GD.IntOpTwoLoc ∧
      (Formalism.L2.Th1.GD.EmbSep → Formalism.L2.Th1.GD.ShapeEigenLoc) := by sorry
