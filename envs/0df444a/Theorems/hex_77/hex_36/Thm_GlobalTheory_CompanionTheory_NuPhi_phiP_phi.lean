-- Prove2me | Theorems.hex_77.hex_36.Thm_GlobalTheory_CompanionTheory_NuPhi_phiP_phi
-- name    : GlobalTheory.CompanionTheory.NuPhi.phiP_phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:45.25676+00:00
-- url     : https://prove2.me/theorems/77362996-cf45-5a83-b083-c9938adf9693
-- title:
--   Nu Phi: phi P phi
-- statement:
--   The Nu Phi construction uses the phi P phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TeichmullerNuFrobeniusCompat.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TeichmullerNuFrobeniusCompat.lean#L42-L45

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_da.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NuPhi
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.NuPhi.phiP_phi (n N : ℕ) (x : (base l).Acr n) :
    Mid.phiP l n N ((base l).phi n x) = (base l).phi n (Mid.phiP l n N x) := by sorry
