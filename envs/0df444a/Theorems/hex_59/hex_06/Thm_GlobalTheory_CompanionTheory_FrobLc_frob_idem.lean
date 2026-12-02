-- Prove2me | Theorems.hex_59.hex_06.Thm_GlobalTheory_CompanionTheory_FrobLc_frob_idem
-- name    : GlobalTheory.CompanionTheory.FrobLc.frob_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:41.962424+00:00
-- url     : https://prove2.me/theorems/5906a40f-99c9-5556-a4f5-f3678c824fcc
-- title:
--   Frob Lc: frob idem
-- statement:
--   The Frob Lc construction uses the frob idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrobIdem.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrobIdem.lean#L16-L19

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_16.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobIdem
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobLc
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.FrobLc.frob_idem (A : PAlg l) (e : A.A) (he : IsIdempotentElem e) : A.frob e = e := by sorry
