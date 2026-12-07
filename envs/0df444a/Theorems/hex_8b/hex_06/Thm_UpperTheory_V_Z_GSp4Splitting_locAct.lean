-- Prove2me | Theorems.hex_8b.hex_06.Thm_UpperTheory_V_Z_GSp4Splitting_locAct
-- name    : UpperTheory.V.Z.GSp4Splitting.locAct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:46:14.459684+00:00
-- url     : https://prove2.me/theorems/8b06b9e5-db08-5209-8e9a-379525b341a7
-- title:
--   GSp4 Splitting: loc Act
-- statement:
--   The GSp4 Splitting construction uses the loc Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LocAct.lean#L185-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LocAct.lean#L185-L214

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_e8.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_HasDerivAtOfDual
import Definitions.hex_1d.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ActEig
import Definitions.hex_5c.hex_83.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_KerReg
import Definitions.hex_0e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_HasInfCharGLIff
import Definitions.hex_a3.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActLoc
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_8d.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LocAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open MeasureTheory PositivityTheory.RgBcC.Bridge
open scoped InnerProductSpace

theorem UpperTheory.V.Z.GSp4Splitting.locAct :
    LocAct := by sorry
