-- Prove2me | Theorems.hex_d4.hex_88.Thm_CrystallinePoints_Pd_Ec_smul
-- name    : CrystallinePoints.Pd.Ec_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:53:15.36958+00:00
-- url     : https://prove2.me/theorems/d4885a57-6359-5895-bc76-601862d2a08c
-- title:
--   Pd: Ec smul
-- statement:
--   The Pd construction uses the Ec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/MemSupOfPullP.lean#L148-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/MemSupOfPullP.lean#L148-L157

import Mathlib
import Definitions.hex_3f.hex_05.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_H1OnPointsEqZeroOfIsIso
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeTangentEqOfCrystallineValuesEq
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_14.hex_f0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MemSupOfPullP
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
open GlobalTheory.AbLaw GlobalTheory.GrpTangent TensorProduct
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R]
variable {E : ETy} (hE : IsE @E) {A B : Over (Sp R)} [GrpObj A] [GrpObj B]
omit [GrpObj A]
include hE

theorem CrystallinePoints.Pd.Ec_smul (c : H1OnPoints (A.hom ≫ 𝟙 _)) (r : R) {Y : Over (Sp R)} (a : Y ⟶ A) (t : Y ⟶ epsR R) :
    Ec E (r • c) a t = Ec E c a (t ≫ GlobalTheory.GrpTangent.epsScale r) := by sorry
