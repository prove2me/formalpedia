-- Prove2me | Theorems.hex_58.hex_74.Thm_GlobalTheory_CompanionTheory_RedInEx_rho_mk
-- name    : GlobalTheory.CompanionTheory.RedInEx.rho_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:09.206594+00:00
-- url     : https://prove2.me/theorems/5874d6c8-37b9-59d1-9a75-302d6a661226
-- title:
--   Red In Ex: rho mk
-- statement:
--   The Red In Ex construction uses the rho mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowersOnFiltration.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowersOnFiltration.lean#L119-L123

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
open PAlg
variable {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A]

theorem GlobalTheory.CompanionTheory.RedInEx.rho_mk (lam : Acris l →+* A) (n : ℕ) (y : (base l).Acr0) :
    rho lam n ((base l).mkAcr n y) = Ideal.Quotient.mk _ (lam0 lam y) := by sorry
