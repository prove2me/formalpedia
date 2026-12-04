-- Prove2me | Theorems.hex_7b.hex_e1.Thm_GlobalTheory_CompanionTheory_ContAcr_pow_eq_of_pow_mem
-- name    : GlobalTheory.CompanionTheory.ContAcr.pow_eq_of_pow_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:52:50.809222+00:00
-- url     : https://prove2.me/theorems/7be14398-2991-5b9c-b804-e45e845367c7
-- title:
--   Cont Acr: pow eq of pow mem
-- statement:
--   The Cont Acr construction uses the pow eq of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L109-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L109-L123

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace

theorem GlobalTheory.CompanionTheory.ContAcr.pow_eq_of_pow_mem {R : Type} [CommRing R] {l n : ℕ} (hl : l.Prime) (hn : (l : R) ^ n = 0) {a b : R}
    (h : (a - b) ^ l ∈ Ideal.span {(l : R)}) : a ^ l ^ n = b ^ l ^ n := by sorry
