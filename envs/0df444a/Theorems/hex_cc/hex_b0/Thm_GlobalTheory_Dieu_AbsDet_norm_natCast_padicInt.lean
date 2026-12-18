-- Prove2me | Theorems.hex_cc.hex_b0.Thm_GlobalTheory_Dieu_AbsDet_norm_natCast_padicInt
-- name    : GlobalTheory.Dieu.AbsDet.norm_natCast_padicInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:51:33.383652+00:00
-- url     : https://prove2.me/theorems/ccb092f3-2cc2-5bc7-9bb4-b55173ac7361
-- title:
--   Abs Det: norm nat Cast padic Int
-- statement:
--   The Abs Det construction uses the norm nat Cast padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompEqZeroOfNotIsIsogeny.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompEqZeroOfNotIsIsogeny.lean#L49-L54

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_d6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittVectorColengthRangeEqDetValuationStatement
import Definitions.hex_e3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDieudonneIntegralityFactorisationStatement
import Definitions.hex_91.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqPowSmulOfPDivGroupTorsionTowerMapStatement
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_dd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneIntegralityAndFaithfulStatement
import Definitions.hex_da.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndIsogenyAlgebraFiniteFinrankLeStatement
import Definitions.hex_b3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndIsogenyAlgebraInjectiveClearDenom
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyCompIffAndDegreeMul
import Definitions.hex_db.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntCastSmulIsogenyDegree
import Definitions.hex_3d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompEqZeroOfNotIsIsogeny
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
open Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.AbsDet

theorem GlobalTheory.Dieu.AbsDet.norm_natCast_padicInt (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    ‖((n : ℕ) : ℤ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by sorry
