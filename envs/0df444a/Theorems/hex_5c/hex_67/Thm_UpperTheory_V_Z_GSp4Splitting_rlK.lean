-- Prove2me | Theorems.hex_5c.hex_67.Thm_UpperTheory_V_Z_GSp4Splitting_rlK
-- name    : UpperTheory.V.Z.GSp4Splitting.rlK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:49.14142+00:00
-- url     : https://prove2.me/theorems/5c67dde1-6cf7-5bcc-a073-efc6f0e93fc9
-- title:
--   GSp4 Splitting: rl K
-- statement:
--   The GSp4 Splitting construction uses the rl K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/HasDerivAtOfDual.lean#L325-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/HasDerivAtOfDual.lean#L325-L330

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_e0.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_UnitaryCurves_StarMulOfPlaces
import Definitions.hex_e8.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_HasDerivAtOfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Finset GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.RgBcC.Bridge PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.GK
open scoped InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.CompactSubgroupTangentSkew

theorem UpperTheory.V.Z.GSp4Splitting.rlK :
    RlK := by sorry
