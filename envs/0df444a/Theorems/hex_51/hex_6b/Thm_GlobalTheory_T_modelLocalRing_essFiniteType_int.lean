-- Prove2me | Theorems.hex_51.hex_6b.Thm_GlobalTheory_T_modelLocalRing_essFiniteType_int
-- name    : GlobalTheory.T.modelLocalRing_essFiniteType_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:52:58.458581+00:00
-- url     : https://prove2.me/theorems/516bb4bb-e5f6-5e9d-bce8-27ca8f1f5666
-- title:
--   T: model Local Ring ess Finite Type int
-- statement:
--   The T construction uses the model Local Ring ess Finite Type int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelLocalRingEssFiniteTypeIntStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelLocalRingEssFiniteTypeIntStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingEssFiniteTypeInt
import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingEssFiniteTypeIntStatement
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

theorem GlobalTheory.T.modelLocalRing_essFiniteType_int : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (M : RatModel o Ω) (x : M.Z), Algebra.EssFiniteType ℤ (M.O x) := by sorry
