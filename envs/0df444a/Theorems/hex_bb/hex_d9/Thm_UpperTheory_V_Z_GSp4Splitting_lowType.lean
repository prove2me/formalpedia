-- Prove2me | Theorems.hex_bb.hex_d9.Thm_UpperTheory_V_Z_GSp4Splitting_lowType
-- name    : UpperTheory.V.Z.GSp4Splitting.lowType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:21:41.338449+00:00
-- url     : https://prove2.me/theorems/bbd9a9ec-7e56-5731-af73-73f06cb4e310
-- title:
--   GSp4 Splitting: low Type
-- statement:
--   The GSp4 Splitting construction uses the low Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowType.lean#L22-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowType.lean#L22-L59

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_83.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeB
import Definitions.hex_48.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ClozelCohomological
import Definitions.hex_16.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
open NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg PositivityTheory.Rg.Cz UpperTheory.V.Z.GSp4Splitting.Low

theorem UpperTheory.V.Z.GSp4Splitting.lowType :
    LowType := by sorry
