-- Prove2me | Theorems.hex_c7.hex_b1.Thm_GlobalTheory_LogCanon_exOf_kapBase
-- name    : GlobalTheory.LogCanon.exOf_kapBase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:24:26.474351+00:00
-- url     : https://prove2.me/theorems/c7b14316-5a2e-51d8-bf45-15d29ef7973d
-- title:
--   Log Canon: ex Of kap Base
-- statement:
--   The Log Canon construction uses the ex Of kap Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsToroidalCanonicalBundleWeightLine.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsToroidalCanonicalBundleWeightLine.lean#L21-L43

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_d7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecDivNonzeroLocusEq
import Definitions.hex_db.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorDetLieEigenpartsToroidalStatement
import Definitions.hex_d2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationComponentIntegralSmoothProjectiv
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_c8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogKodairaSpencerDivisorToroidalComponentStatement
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToroidalCanonicalBundleWeightLine
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_1e.hex_c5.Thm_GlobalTheory_LevelUnique_move
import Theorems.hex_f6.hex_b8.Thm_GlobalTheory_ShFam_Descent_Chart_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
open GlobalTheory GlobalTheory.LogCanon

theorem GlobalTheory.LogCanon.exOf_kapBase {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    (Dw : Datum H) :
    (fun ix : Ix Dw => Option.elim ix 0 fun x =>
      (fun τ : E →+* ℂ => if τ (H.rt : E) = H.rt0 then (Dw.q : ℤ) else Dw.p) x.1) =
      AllWt.exOf Dw (kapBase Dw) 0 := by sorry
