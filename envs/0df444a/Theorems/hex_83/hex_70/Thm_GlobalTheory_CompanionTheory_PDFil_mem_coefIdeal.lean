-- Prove2me | Theorems.hex_83.hex_70.Thm_GlobalTheory_CompanionTheory_PDFil_mem_coefIdeal
-- name    : GlobalTheory.CompanionTheory.PDFil.mem_coefIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:59.550331+00:00
-- url     : https://prove2.me/theorems/8370b8f4-738d-5bd2-9762-8c5edb06201a
-- title:
--   PDFil: mem coef Ideal
-- statement:
--   The PDFil construction uses the mem coef Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerPolynomialFiltration.lean#L101-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerPolynomialFiltration.lean#L101-L102

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDFil
variable {B : Type} [CommRing B] {J : Ideal B}

theorem GlobalTheory.CompanionTheory.PDFil.mem_coefIdeal (δ : DividedPowers J) (Q : PDPoly B) (r : ℕ) (z : Q.P) :
    z ∈ coefIdeal δ Q r ↔ z ∈ coefFil δ Q r := by sorry
