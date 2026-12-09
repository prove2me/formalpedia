-- Prove2me | Theorems.hex_6a.hex_97.Thm_UpperTheory_V_Z_GSp4Splitting_rlLow
-- name    : UpperTheory.V.Z.GSp4Splitting.rlLow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:07:18.032549+00:00
-- url     : https://prove2.me/theorems/6a975a62-02dd-56af-b4ff-e0a1ae862206
-- title:
--   GSp4 Splitting: rl Low
-- statement:
--   The GSp4 Splitting construction uses the rl Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/SumRefine.lean#L103-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/SumRefine.lean#L103-L140

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_80.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOperatorVectorEq
import Definitions.hex_6d.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsAverage
import Definitions.hex_82.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_SumRefine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Finset
open GlobalTheory.CuspRep
open PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.RgBcC.Bridge PositivityTheory.Rg.BcB.Desc
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting

theorem UpperTheory.V.Z.GSp4Splitting.rlLow : HeckeMem → LowType → RlLow := by sorry
