-- Prove2me | Theorems.hex_68.hex_42.Thm_GlobalTheory_T_diagonalComplementSecondProjection_isFinite_etale
-- name    : GlobalTheory.T.diagonalComplementSecondProjection_isFinite_etale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:01.219254+00:00
-- url     : https://prove2.me/theorems/6842542e-2ba6-59b2-9f3d-131e1215aa64
-- title:
--   T: diagonal Complement Second Projection is Finite etale
-- statement:
--   The T construction uses the diagonal Complement Second Projection is Finite etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DiagonalComplementSecondProjectionIsFiniteEtaleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DiagonalComplementSecondProjectionIsFiniteEtaleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_79.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagonalComplementSecondProjectionIsFiniteEtale
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_53.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagonalComplementSecondProjectionIsFiniteEtaleStatement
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

theorem GlobalTheory.T.diagonalComplementSecondProjection_isFinite_etale : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f], IsFinite (GlobalTheory.EtC.Tr.diagComplHom f) ∧ Etale (GlobalTheory.EtC.Tr.diagComplHom f) := by sorry
