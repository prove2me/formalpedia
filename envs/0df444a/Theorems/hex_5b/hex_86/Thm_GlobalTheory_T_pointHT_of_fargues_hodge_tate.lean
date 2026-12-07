-- Prove2me | Theorems.hex_5b.hex_86.Thm_GlobalTheory_T_pointHT_of_fargues_hodge_tate
-- name    : GlobalTheory.T.pointHT_of_fargues_hodge_tate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:37.671396+00:00
-- url     : https://prove2.me/theorems/5b866302-06c4-5ca5-a75f-faa0ee4dbf17
-- title:
--   T: point HT of fargues hodge tate
-- statement:
--   The T construction uses the point HT of fargues hodge tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PointHTOfFarguesHodgeTateStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PointHTOfFarguesHodgeTateStatement.lean#L6-L7

import Mathlib
import Definitions.hex_38.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointHTOfFarguesHodgeTate
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_d2.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointHTOfFarguesHodgeTateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pointHT_of_fargues_hodge_tate : FarguesHodgeTate → PointHT := by sorry
