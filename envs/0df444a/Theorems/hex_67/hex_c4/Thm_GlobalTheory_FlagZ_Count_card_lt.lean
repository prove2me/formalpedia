-- Prove2me | Theorems.hex_67.hex_c4.Thm_GlobalTheory_FlagZ_Count_card_lt
-- name    : GlobalTheory.FlagZ.Count.card_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:40.895076+00:00
-- url     : https://prove2.me/theorems/67c476c5-5f42-526c-8974-5526e2aa6514
-- title:
--   Count: card lt
-- statement:
--   The Count construction uses the card lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L18-L22

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Count

theorem GlobalTheory.FlagZ.Count.card_lt (N : ℕ) : Nat.card {y : Fin N × Fin N // y.2 < y.1} = N * (N - 1) / 2 := by sorry
