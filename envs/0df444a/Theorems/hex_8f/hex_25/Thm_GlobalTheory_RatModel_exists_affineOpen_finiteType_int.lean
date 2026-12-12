-- Prove2me | Theorems.hex_8f.hex_25.Thm_GlobalTheory_RatModel_exists_affineOpen_finiteType_int
-- name    : GlobalTheory.RatModel.exists_affineOpen_finiteType_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:17:51.694044+00:00
-- url     : https://prove2.me/theorems/8f250e72-8ac4-547c-9b42-13cbe98b9b1a
-- title:
--   Rat Model: exists affine Open finite Type int
-- statement:
--   The Rat Model construction uses the exists affine Open finite Type int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineOpenFiniteTypeIntOfModel.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineOpenFiniteTypeIntOfModel.lean#L14-L31

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_bb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PadicIntermediateFieldIntRingCompleteDvr
import Definitions.hex_a8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineOpenFiniteTypeIntOfModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical

theorem GlobalTheory.RatModel.exists_affineOpen_finiteType_int : ∀ (o' Ω : Type) [CommRing o'] [Field Ω] [Algebra o' Ω] [ArithBase o' Ω] (M : RatModel o' Ω) (x : M.Z), ∃ U : M.Z.Opens, IsAffineOpen U ∧ x ∈ U ∧ Algebra.FiniteType ℤ Γ(M.Z, U) := by sorry
