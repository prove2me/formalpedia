-- Prove2me | Theorems.hex_54.hex_ec.Thm_UpperTheory_V_Z_GSp4Splitting_rlTheta
-- name    : UpperTheory.V.Z.GSp4Splitting.rlTheta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:04:24.979483+00:00
-- url     : https://prove2.me/theorems/54ece897-fe09-543d-bd9a-3d9953ecaf48
-- title:
--   GSp4 Splitting: rl Theta
-- statement:
--   The GSp4 Splitting construction uses the rl Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/RlTheta.lean#L46-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/RlTheta.lean#L46-L60

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_dd.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaInvolution
import Definitions.hex_e0.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_RlTheta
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
open NumberField GlobalTheory.CuspRep PositivityTheory.Rg.BcB GlobalTheory.CompanionTheory.TwY GlobalTheory.CompanionTheory.TwY.ThInv
open scoped InnerProductSpace ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting

theorem UpperTheory.V.Z.GSp4Splitting.rlTheta : RlTheta := by sorry
