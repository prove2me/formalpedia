-- Prove2me | Theorems.hex_64.hex_41.Thm_GlobalTheory_CompanionTheory_ChartBijOf_away_of_equiv
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.away_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:18:39.049979+00:00
-- url     : https://prove2.me/theorems/64410d49-a6b5-5c61-b76e-342c6ed40364
-- title:
--   Chart Bij Of: away of equiv
-- statement:
--   The Chart Bij Of construction uses the away of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L184-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L184-L206

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT

theorem GlobalTheory.CompanionTheory.ChartBijOf.away_of_equiv {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S']
    (e₁ : R ≃+* R') (e₂ : S ≃+* S') (h : ∀ x, e₂ (algebraMap R S x) = algebraMap R' S' (e₁ x)) (x : R)
    (hx : IsLocalization.Away (e₁ x) S') : IsLocalization.Away x S := by sorry
