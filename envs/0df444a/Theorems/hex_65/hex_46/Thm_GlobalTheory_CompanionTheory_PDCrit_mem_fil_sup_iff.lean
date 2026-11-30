-- Prove2me | Theorems.hex_65.hex_46.Thm_GlobalTheory_CompanionTheory_PDCrit_mem_fil_sup_iff
-- name    : GlobalTheory.CompanionTheory.PDCrit.mem_fil_sup_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:56:26.574017+00:00
-- url     : https://prove2.me/theorems/654624da-825b-51d3-9f5f-47da4ea5f8ba
-- title:
--   PDCrit: mem fil sup iff
-- statement:
--   The PDCrit construction uses the mem fil sup iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerEnvelopeFiltration.lean#L47-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerEnvelopeFiltration.lean#L47-L79

import Mathlib
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Definitions.hex_c2.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltrationStatement
import Definitions.hex_3a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdealStatement
import Definitions.hex_41.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDCrit

theorem GlobalTheory.CompanionTheory.PDCrit.mem_fil_sup_iff {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) (r : ℕ) (c : B)
    (z : (pq B).P) :
    z ∈ fil (eta δ) r ⊔ Ideal.span {algebraMap B (pq B).P c} ↔
      ∀ k, (pq B).e.repr z k ∈ fil δ (r - k) ⊔ Ideal.span {c} := by sorry
