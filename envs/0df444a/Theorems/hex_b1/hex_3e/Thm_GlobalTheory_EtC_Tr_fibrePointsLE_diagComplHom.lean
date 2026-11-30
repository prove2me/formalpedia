-- Prove2me | Theorems.hex_b1.hex_3e.Thm_GlobalTheory_EtC_Tr_fibrePointsLE_diagComplHom
-- name    : GlobalTheory.EtC.Tr.fibrePointsLE_diagComplHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:20.705186+00:00
-- url     : https://prove2.me/theorems/b13ea900-772b-5fbf-91b8-76a0312ea8ca
-- title:
--   Tr: fibre Points LE diag Compl Hom
-- statement:
--   The Tr construction uses the fibre Points LE diag Compl Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FibreFieldPointsCardLEDiagonalComplementSecondPr.lean#L7-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FibreFieldPointsCardLEDiagonalComplementSecondPr.lean#L7-L47

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibreFieldPointsCardLEDiagonalComplementSecondPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr

theorem GlobalTheory.EtC.Tr.fibrePointsLE_diagComplHom {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] (n : ℕ)
    (h : FibrePointsLE f (n + 1)) : FibrePointsLE (diagComplHom f) n := by sorry
