-- Prove2me | Theorems.hex_9b.hex_98.Thm_GlobalTheory_CompanionTheory_EtReduction_zeta_red
-- name    : GlobalTheory.CompanionTheory.EtReduction.zeta_red
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:44:42.318348+00:00
-- url     : https://prove2.me/theorems/9b98a418-29b2-5adb-867b-e5ffd46b003d
-- title:
--   Et Reduction: zeta red
-- statement:
--   The Et Reduction construction uses the zeta red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean#L50-L55

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDivPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtReduction
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.EtReduction.zeta_red (r : Roots l) (A : PAlg l) (n : ℕ) :
    (r.zeta A n).1 = (primRes (𝟙 (SU A)) (r.zeta A (n + 1))).1 ^ (l ^ (n + 1) / l ^ n) := by sorry
