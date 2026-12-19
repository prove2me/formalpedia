-- Prove2me | Theorems.hex_cd.hex_98.Thm_UpperTheory_V_Z_GSp4Splitting_rlFin
-- name    : UpperTheory.V.Z.GSp4Splitting.rlFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T05:46:31.549749+00:00
-- url     : https://prove2.me/theorems/cd98d773-fcf8-5870-8eba-47412cd07494
-- title:
--   GSp4 Splitting: rl Fin
-- statement:
--   The GSp4 Splitting construction uses the rl Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/EqZeroOfGrid.lean#L127-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/EqZeroOfGrid.lean#L127-L148

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_b9.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_FiniteTypes_FintypeHolds
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_46.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_EqZeroOfGrid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.RgBcC.Bridge PositivityTheory.Rg.BcB.Desc
open scoped Classical
open UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.RealLieFiniteness PositivityTheory.Rg.BcB.E.E3.fintype

theorem UpperTheory.V.Z.GSp4Splitting.rlFin :
    RlFin := by sorry
