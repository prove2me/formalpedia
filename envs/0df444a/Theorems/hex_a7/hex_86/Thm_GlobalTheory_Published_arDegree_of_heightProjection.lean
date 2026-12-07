-- Prove2me | Theorems.hex_a7.hex_86.Thm_GlobalTheory_Published_arDegree_of_heightProjection
-- name    : GlobalTheory.Published.arDegree_of_heightProjection
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:59:41.592394+00:00
-- url     : https://prove2.me/theorems/a78635bf-05a6-5aa8-951c-d9f077b32bf1
-- title:
--   Published: ar Degree of height Projection
-- statement:
--   The Published construction uses the ar Degree of height Projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectionFormulaAndChernDegreeOfHeightProjectio.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectionFormulaAndChernDegreeOfHeightProjectio.lean#L10-L11

import Mathlib
import Definitions.hex_53.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GenericOfIsIsoRestrict_b1b2d6bc2924fe46
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithInterProjectionFormulaOfHeightProjectionForStatement
import Definitions.hex_e3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeEqChernFormIntegralOfComplexCaseStatement
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionFormulaAndChernDegreeOfHeightProjectio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.arDegree_of_heightProjection : HeightProjection → ChernDegreeComplex → ArDegree := by sorry
