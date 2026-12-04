-- Prove2me | Theorems.hex_76.hex_3d.Thm_GlobalTheory_CompanionTheory_RelKill_relNull_top
-- name    : GlobalTheory.CompanionTheory.RelKill.relNull_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:44:47.018903+00:00
-- url     : https://prove2.me/theorems/763dc5b3-c815-54f3-847a-01825a435da7
-- title:
--   Rel Kill: rel Null top
-- statement:
--   The Rel Kill construction uses the rel Null top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L118-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L118-L146

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.RelKill.relNull_top (hT : TopRes) (F : C ⥤ ModuleCat.{0} R) {Q : ObjectProperty C} (hQ : Cosieve Q)
    (Wt Wp : ObjectProperty C) (hWt : ∀ T, Wt T) (h : Wp ≤ Wt) {n : ℕ}
    (hb : Function.Bijective ((RC.res F hQ h).mapH (n + 2))) (y : CH.Cn F (n + 2)) (hy : CH.d F (n + 2) y = 0)
    (hyr : y ∈ relS F Q (n + 2)) (x : (RC F Wp hQ).X (n + 2)) (hx : x.1 = (CH.Mor.restrict F Wp.ι).pullC (n + 2) y)
    (hB : x ∈ (RC F Wp hQ).B (n + 2)) : RelNull F Q (n + 2) y := by sorry
