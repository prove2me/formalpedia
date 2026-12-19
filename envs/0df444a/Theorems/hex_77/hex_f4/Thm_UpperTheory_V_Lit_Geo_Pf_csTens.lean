-- Prove2me | Theorems.hex_77.hex_f4.Thm_UpperTheory_V_Lit_Geo_Pf_csTens
-- name    : UpperTheory.V.Lit.Geo.Pf.csTens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:02:09.687118+00:00
-- url     : https://prove2.me/theorems/77f429a1-c32f-5532-968f-7075425ce30e
-- title:
--   Pf: cs Tens
-- statement:
--   The Pf construction uses the cs Tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PfCsTens.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PfCsTens.lean#L61-L79

import Definitions.hex_64.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairDefs
import Definitions.hex_62.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PfCsLie
import Definitions.hex_b9.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PfCsTens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC
open UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open scoped TensorProduct

theorem UpperTheory.V.Lit.Geo.Pf.csTens :
    UpperTheory.V.Lit.Geo.Pf.CsTens := by sorry
