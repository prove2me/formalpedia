-- Prove2me | Theorems.hex_87.hex_ef.Thm_GlobalTheory_Dieu_CharpolyAV_rho_pow
-- name    : GlobalTheory.Dieu.CharpolyAV.rho_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:54:13.568186+00:00
-- url     : https://prove2.me/theorems/87ef0971-f767-5d61-8183-1bc9a3e825ce
-- title:
--   Charpoly AV: rho pow
-- statement:
--   The Charpoly AV construction uses the rho pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyMapEq.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyMapEq.lean#L47-L59

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_9b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicIntCharpolyCommuteFrobeniusSemilinearStatement
import Definitions.hex_3d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompEqZeroOfNotIsIsogeny
import Definitions.hex_ec.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTowerAndHeightEqTwoDimStatement
import Definitions.hex_4c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorProperties
import Definitions.hex_4f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneTheoryVEqVerschiebungInjectiveStatement
import Definitions.hex_2c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEqStatement
import Definitions.hex_ef.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativePolynomialFunctionEqNormFormStatement
import Definitions.hex_f2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpecStatement
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomDegreeIntegerCombinationIsHomogeneousStatement
import Definitions.hex_ac.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetAevalEqProdArootsCharpolyStatement
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyCompIffAndDegreeMul
import Definitions.hex_b1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdAevalPadicRootsCharpolyEqDetStatement
import Definitions.hex_20.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegAevalEqProdArootsStatement
import Definitions.hex_ed.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyMapEq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.AV GlobalTheory.AV.AbVar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.MonObj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.CharpolyAV
variable {p : ℕ} [Fact p.Prime] (T : Theory p) {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {A : AbVar k} {G : PDivGroup p k} (t : G.TorsionTower A.X)

theorem GlobalTheory.Dieu.CharpolyAV.rho_pow (f : End A) (n : ℕ) : rho T t (f ^ n) = rho T t f ^ n := by sorry
