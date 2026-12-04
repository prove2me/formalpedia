-- Prove2me | Theorems.hex_88.hex_a3.Thm_GlobalTheory_CompanionTheory_KunGlue_Transfer_cls_mu_right
-- name    : GlobalTheory.CompanionTheory.KunGlue.Transfer.cls_mu_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:26:01.957331+00:00
-- url     : https://prove2.me/theorems/88a3f649-a290-5f96-8a5d-a988b99b3a14
-- title:
--   Transfer: cls mu right
-- statement:
--   The Transfer construction uses the cls mu right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairingIsoOfComponentIsos.lean#L62-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairingIsoOfComponentIsos.lean#L62-L80

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_93.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingIsoOfComponentIsos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.Transfer
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.KunGlue.Transfer.cls_mu_right {A B M : Cx.{1} K} (pr : CxPairing A B M) {p q n : ℕ} (h : p + q = n) {x : A.X p} {y y' : B.X q}
    (hx : A.d p x = 0) {hy : B.d q y = 0} {hy' : B.d q y' = 0} {hz : M.d n (pr.μ h x y) = 0}
    {hz' : M.d n (pr.μ h x y') = 0} (e : B.cls y hy = B.cls y' hy') :
    M.cls (pr.μ h x y) hz = M.cls (pr.μ h x y') hz' := by sorry
