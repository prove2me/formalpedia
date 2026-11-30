-- Prove2me | Theorems.hex_ab.hex_e5.Thm_GlobalTheory_T_fibreFieldPointsCardLE_diagonalComplementSecondProjection
-- name    : GlobalTheory.T.fibreFieldPointsCardLE_diagonalComplementSecondProjection
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:09.08014+00:00
-- url     : https://prove2.me/theorems/abe520ea-3984-5f3d-9800-40fed9f2d1be
-- title:
--   T: fibre Field Points Card LE diagonal Complement Second Projection
-- statement:
--   The T construction uses the fibre Field Points Card LE diagonal Complement Second Projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FibreFieldPointsCardLEDiagonalComplementSecondPrStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FibreFieldPointsCardLEDiagonalComplementSecondPrStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibreFieldPointsCardLEDiagonalComplementSecondPr
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_79.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibreFieldPointsCardLEDiagonalComplementSecondPrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fibreFieldPointsCardLE_diagonalComplementSecondProjection : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] (n : ℕ), GlobalTheory.EtC.Tr.FibrePointsLE f (n + 1) → GlobalTheory.EtC.Tr.FibrePointsLE (GlobalTheory.EtC.Tr.diagComplHom f) n := by sorry
