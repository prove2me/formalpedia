-- Prove2me | Theorems.hex_9e.hex_6f.Thm_UpperTheory_V_Z_GSp4Splitting_rlEx
-- name    : UpperTheory.V.Z.GSp4Splitting.rlEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:00:15.031066+00:00
-- url     : https://prove2.me/theorems/9e6fafed-aaa2-551d-854a-c2271a2c2ce6
-- title:
--   GSp4 Splitting: rl Ex
-- statement:
--   The GSp4 Splitting construction uses the rl Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/ContOfRightInv.lean#L115-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/ContOfRightInv.lean#L115-L140

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_dd.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaInvolution
import Definitions.hex_6a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_ContOfRightInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.CompanionTheory.TwY PositivityTheory.RgBcC.Bridge
noncomputable section

theorem UpperTheory.V.Z.GSp4Splitting.rlEx :
    PetEx → HeckeMem → RlEx := by sorry
