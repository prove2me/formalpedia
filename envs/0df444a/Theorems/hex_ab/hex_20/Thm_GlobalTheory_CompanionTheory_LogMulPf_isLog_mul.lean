-- Prove2me | Theorems.hex_ab.hex_20.Thm_GlobalTheory_CompanionTheory_LogMulPf_isLog_mul
-- name    : GlobalTheory.CompanionTheory.LogMulPf.isLog_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:42.916422+00:00
-- url     : https://prove2.me/theorems/ab209eb8-4ff1-5791-8f9d-5824f96b8d92
-- title:
--   Log Mul Pf: is Log mul
-- statement:
--   The Log Mul Pf construction uses the is Log mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorialAcr.lean#L62-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorialAcr.lean#L62-L84

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_44.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorialAcr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogMulPf
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LogMulPf.isLog_mul (hLA : LogAlg) (A : PAlg l) (n : ℕ) (w w' : A.W) (y y' : A.Acr n)
    (hy : IsLog A n w y) (hy' : IsLog A n w' y') : IsLog A n (w * w') (y + y') := by sorry
