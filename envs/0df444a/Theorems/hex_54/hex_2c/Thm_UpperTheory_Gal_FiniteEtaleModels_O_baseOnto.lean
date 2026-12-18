-- Prove2me | Theorems.hex_54.hex_2c.Thm_UpperTheory_Gal_FiniteEtaleModels_O_baseOnto
-- name    : UpperTheory.Gal.FiniteEtaleModels.O.baseOnto
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T04:51:14.74561+00:00
-- url     : https://prove2.me/theorems/542c41e4-a377-5f33-b52d-4b244b7f7088
-- title:
--   O: base Onto
-- statement:
--   The O construction uses the base Onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/OBaseOnto.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/OBaseOnto.lean#L14-L41

import Definitions.hex_38.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LiftUnit
import Definitions.hex_4b.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OClsAt
import Definitions.hex_d5.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsogenyClassExistsOfQuotient
import Definitions.hex_55.hex_41.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientModuliObjectExists
import Definitions.hex_3f.hex_f3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientMapComp
import Definitions.hex_66.hex_1a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientUniqueOfComp
import Definitions.hex_a6.hex_a0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientLevelOfLatticeGeneration
import Definitions.hex_4e.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LatticeGeneration
import Definitions.hex_ab.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OBaseOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo

theorem UpperTheory.Gal.FiniteEtaleModels.O.baseOnto :
    UpperTheory.Gal.FiniteEtaleModels.BaseOnto := by sorry
