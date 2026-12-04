-- Prove2me | Theorems.hex_9f.hex_40.Thm_GlobalTheory_CompanionTheory_RedInEx_eq_of_fact_mul
-- name    : GlobalTheory.CompanionTheory.RedInEx.eq_of_fact_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:36.041097+00:00
-- url     : https://prove2.me/theorems/9f40b6cb-7fcf-53c0-8d61-608fe316f983
-- title:
--   Red In Ex: eq of fact mul
-- statement:
--   The Red In Ex construction uses the eq of fact mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowersOnFiltration.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowersOnFiltration.lean#L50-L55

import Mathlib
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Definitions.hex_3c.hex_bd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_af.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_JEqPdPow
import Definitions.hex_76.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowersOnFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedInEx
variable {A : Type} [CommRing A] {I : Ideal A} {γ : DividedPowers I} {l s : ℕ}

theorem GlobalTheory.CompanionTheory.RedInEx.eq_of_fact_mul (hb : TFBase γ l s) (k : ℕ) {x y : A} (h : (k.factorial : A) * x = (k.factorial : A) * y) :
    x = y := by sorry
