-- Prove2me | Theorems.hex_82.hex_f7.Thm_GlobalTheory_CompanionTheory_KunGlue_Glue_prodR_cls
-- name    : GlobalTheory.CompanionTheory.KunGlue.Glue.prodR_cls
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:48:56.024815+00:00
-- url     : https://prove2.me/theorems/82f7f653-08f5-5443-8da3-0d02e9719b21
-- title:
--   Glue: prod R cls
-- statement:
--   The Glue construction uses the prod R cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairingRestrictionNatural.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairingRestrictionNatural.lean#L126-L129

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_64.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorDirectSumBasisEquivStatement
import Definitions.hex_d6.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftSumDifferentialCompatStatement
import Definitions.hex_b3.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingRestrictionNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.Glue
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.KunGlue.Glue.prodR_cls {C D E : Cx.{1} K} (p : CxPairing C D E) {i j n : ℕ} (h : i + j = n) (x : C.X i) (hx : C.d i x = 0)
    (y : D.X j) (hy : D.d j y = 0) (hz : E.d n (p.μ h x y) = 0) :
    prodR p h y hy (C.cls x hx) = E.cls (p.μ h x y) hz := by sorry
