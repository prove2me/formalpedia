-- Prove2me | Theorems.hex_a2.hex_db.Thm_UpperTheory_V_Lit_Geo_Cs_galois_twist_preserves_siegel_bound
-- name    : UpperTheory.V.Lit.Geo.Cs.galois_twist_preserves_siegel_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:34:18.477578+00:00
-- url     : https://prove2.me/theorems/a2db5860-960d-5c54-b718-b1357b0bd489
-- title:
--   Cs: galois twist preserves siegel bound
-- statement:
--   The Cs construction uses the galois twist preserves siegel bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/G2Assumption.lean#L71-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/G2Assumption.lean#L71-L167

import Definitions.hex_8a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsStmt
import Definitions.hex_75.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_StepEx
import Definitions.hex_06.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullFieldDef
import Definitions.hex_6c.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullFieldFlow
import Definitions.hex_e5.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullLevGood
import Definitions.hex_32.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullLevD
import Definitions.hex_1d.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullOmGood
import Definitions.hex_37.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullOmHom
import Definitions.hex_19.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ExistsCurve
import Definitions.hex_07.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_CorrUniq
import Definitions.hex_9e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_LocSec
import Definitions.hex_ef.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_Imports
import Definitions.hex_23.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ConeConvex
import Definitions.hex_d0.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_G2Assumption
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Geo.Cs Filter Topology
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
set_option maxHeartbeats 1600000

theorem UpperTheory.V.Lit.Geo.Cs.galois_twist_preserves_siegel_bound (h1 : LamEx) (h2 : DescEx) (h3 : DescFun) (h4 : RapidAll) (h5 : CorrSz) (h6 : DecP)
    (h7 : DecK) (h8 : Loc) (h9 : GeoSum) (h10 : GeoRet) (h11 : Supp) : G2 := by sorry
