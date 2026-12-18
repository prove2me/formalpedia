-- Prove2me | Theorems.hex_a0.hex_d7.Thm_UpperTheory_Gal_FiniteEtaleModels_O_clsAt
-- name    : UpperTheory.Gal.FiniteEtaleModels.O.clsAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:48:51.486246+00:00
-- url     : https://prove2.me/theorems/a0d706cf-7d5b-5a2b-bbe4-84b2becd4943
-- title:
--   O: cls At
-- statement:
--   The O construction uses the cls At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/OClsAt.lean#L29-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/OClsAt.lean#L29-L71

import Mathlib
import Definitions.hex_38.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LiftUnit
import Definitions.hex_a1.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ORaise
import Definitions.hex_1d.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OOResim
import Definitions.hex_79.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OLiftSys
import Definitions.hex_4e.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LatticeGeneration
import Definitions.hex_55.hex_41.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientModuliObjectExists
import Definitions.hex_3f.hex_f3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientMapComp
import Definitions.hex_a6.hex_a0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientLevelOfLatticeGeneration
import Definitions.hex_99.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevExistsPull
import Definitions.hex_ae.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevGrp
import Definitions.hex_4b.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OClsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open UpperTheory UpperTheory.Gal UpperTheory.Gal.FiniteEtaleModels UpperTheory.Gal.FiniteEtaleModels.O

theorem UpperTheory.Gal.FiniteEtaleModels.O.clsAt : ClsAt := by sorry
