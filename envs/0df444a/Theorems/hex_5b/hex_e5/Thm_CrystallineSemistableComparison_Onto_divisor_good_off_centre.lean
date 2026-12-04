-- Prove2me | Theorems.hex_5b.hex_e5.Thm_CrystallineSemistableComparison_Onto_divisor_good_off_centre
-- name    : CrystallineSemistableComparison.Onto.divisor_good_off_centre
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:20:39.325162+00:00
-- url     : https://prove2.me/theorems/5be5795b-3478-52d8-bdf2-dc1e14438505
-- title:
--   Onto: divisor good off centre
-- statement:
--   The Onto construction uses the divisor good off centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L90-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L90-L111

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}

theorem CrystallineSemistableComparison.Onto.divisor_good_off_centre (B : Blow q i π D d) (V' : Y.Opens) (σ' : (V' : Scheme.{0}) ⟶ D.Y) (hσ : σ' ≫ D.f = V'.ι)
    (hV' : V' ≤ π ⁻¹ᵁ B.U) (ha : IsAffineOpen V') (n : ℕ) (c : Coord (π ≫ q) V' n) : DGood2 B V' σ' := by sorry
