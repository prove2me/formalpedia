-- Prove2me | Theorems.hex_ad.hex_33.Thm_GlobalTheory_CompanionTheory_EtReduction_fred_of_etRed
-- name    : GlobalTheory.CompanionTheory.EtReduction.fred_of_etRed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:42.790104+00:00
-- url     : https://prove2.me/theorems/ad33fcad-bc87-5e09-8c91-862e85a1767a
-- title:
--   Et Reduction: fred of et Red
-- statement:
--   The Et Reduction construction uses the fred of et Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean#L94-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean#L94-L105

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

theorem GlobalTheory.CompanionTheory.EtReduction.fred_of_etRed : EtRed → FRed := by sorry
