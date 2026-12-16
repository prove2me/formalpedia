-- Prove2me | Theorems.hex_92.hex_0f.Thm_GlobalTheory_T_modelLocalRing_residueField_finite_of_closedPoint
-- name    : GlobalTheory.T.modelLocalRing_residueField_finite_of_closedPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:52:58.666972+00:00
-- url     : https://prove2.me/theorems/920ffa97-fac5-55d6-b114-4a181884f72c
-- title:
--   T: model Local Ring residue Field finite of closed Point
-- statement:
--   The T construction uses the model Local Ring residue Field finite of closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelLocalRingResidueFieldFiniteOfClosedPointStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelLocalRingResidueFieldFiniteOfClosedPointStatement.lean#L7-L8

import Mathlib
import Definitions.hex_29.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingResidueFieldFiniteOfClosedPoint
import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_db.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingResidueFieldFiniteOfClosedPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modelLocalRing_residueField_finite_of_closedPoint : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (M : RatModel o Ω) (x : M.Z), IsClosed ({x} : Set M.Z) → Finite (ResidueField (M.O x)) := by sorry
