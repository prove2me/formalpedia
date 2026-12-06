-- Prove2me | Theorems.hex_ac.hex_9e.Thm_GlobalTheory_CompanionTheory_BaseChangeFrob_w_frobenius
-- name    : GlobalTheory.CompanionTheory.BaseChangeFrob.w_frobenius
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:59:07.601063+00:00
-- url     : https://prove2.me/theorems/ac9e9df5-eeaa-5c22-9afc-51be74543196
-- title:
--   Base Change Frob: w frobenius
-- statement:
--   The Base Change Frob construction uses the w frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittComparisonFrobeniusCompat.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittComparisonFrobeniusCompat.lean#L36-L45

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_87.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonFrobeniusCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BaseChangeFrob
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.CompanionTheory.BaseChangeFrob.w_frobenius (r : CrystallineSemistableComparison.Res l K) (w : WittVector l r.k) :
    ACris.phi ℂ_[l] l (r.w w) = r.w (WittVector.frobenius w) := by sorry
