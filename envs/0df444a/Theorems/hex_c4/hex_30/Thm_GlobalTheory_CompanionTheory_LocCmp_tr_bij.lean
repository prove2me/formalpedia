-- Prove2me | Theorems.hex_c4.hex_30.Thm_GlobalTheory_CompanionTheory_LocCmp_tr_bij
-- name    : GlobalTheory.CompanionTheory.LocCmp.tr_bij
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:34:54.19327+00:00
-- url     : https://prove2.me/theorems/c43058bf-939e-5613-86f1-bc46d1a1b4f9
-- title:
--   Loc Cmp: tr bij
-- statement:
--   The Loc Cmp construction uses the tr bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L132-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L132-L139

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {D D' P P' : Type 1} [Category.{0} D] [Category.{0} D'] [Category.{0} P] [Category.{0} P']
  {F : D ⥤ ModuleCat.{0} R} {F' : D' ⥤ ModuleCat.{0} R}

theorem GlobalTheory.CompanionTheory.LocCmp.tr_bij (m₀ : CH.Mor F F' (RingHom.id R)) {L : P ⥤ D} {L' : P' ⥤ D'} (K : P' ⥤ P) (η : K ⋙ L ⟶ L' ⋙ m₀.G)
    {U : D ⥤ P} {U' : D' ⥤ P'} (a : L ⊣ U) (a' : L' ⊣ U') (n : ℕ) :
    Function.Bijective (m₀.pull n) ↔ Function.Bijective ((tr m₀ L L' K η).pull n) := by sorry
