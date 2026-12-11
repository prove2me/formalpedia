-- Prove2me | Theorems.hex_6b.hex_ba.Thm_CrystallinePoints_Pd_spMap_fstHomPt
-- name    : CrystallinePoints.Pd.spMap_fstHomPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:10:48.626594+00:00
-- url     : https://prove2.me/theorems/6bba6a3d-1240-5a41-b0bc-a1f2cb9c89ba
-- title:
--   Pd: sp Map fst Hom Pt
-- statement:
--   The Pd construction uses the sp Map fst Hom Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/EqOneOfIsRep.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/EqOneOfIsRep.lean#L124-L125

import Mathlib
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineClassMemHodgeFiltrationOfCechRepZero
import Definitions.hex_27.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTriviali
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_4e.hex_40.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_EqOneOfIsRep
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
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
open GlobalTheory.Points GlobalTheory.CechKS.PrismDlog
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]

theorem CrystallinePoints.Pd.spMap_fstHomPt (P : Pt (epsR K ⊗ A).hom) : spMap (fstHomPt P) = P.x ≫ (fst (epsR K) A).left := by sorry
