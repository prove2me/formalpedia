-- Prove2me | Theorems.hex_94.hex_0c.Thm_GlobalTheory_CompanionTheory_PDFil_coefFil_le_fil
-- name    : GlobalTheory.CompanionTheory.PDFil.coefFil_le_fil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:03.46362+00:00
-- url     : https://prove2.me/theorems/940c3457-dbd2-5e29-9fa1-ac03ce90aca0
-- title:
--   PDFil: coef Fil le fil
-- statement:
--   The PDFil construction uses the coef Fil le fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerPolynomialFiltration.lean#L196-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerPolynomialFiltration.lean#L196-L206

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

theorem GlobalTheory.CompanionTheory.PDFil.coefFil_le_fil (δ : DividedPowers J) (Q : PDPoly B) (η : DividedPowers (Q.ext J))
    (h : Q.IsStd δ η) (r : ℕ) {z : Q.P} (hz : z ∈ coefFil δ Q r) : z ∈ GlobalTheory.PDA.fil η r := by sorry
