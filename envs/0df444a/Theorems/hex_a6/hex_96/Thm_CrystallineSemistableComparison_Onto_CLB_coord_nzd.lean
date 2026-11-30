-- Prove2me | Theorems.hex_a6.hex_96.Thm_CrystallineSemistableComparison_Onto_CLB_coord_nzd
-- name    : CrystallineSemistableComparison.Onto.CLB.coord_nzd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:28.31713+00:00
-- url     : https://prove2.me/theorems/a696b7fe-2f49-5946-96c4-ecef7b7df790
-- title:
--   CLB: coord nzd
-- statement:
--   The CLB construction uses the coord nzd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBGen.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBGen.lean#L26-L50

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_94.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.CLB

theorem CrystallineSemistableComparison.Onto.CLB.coord_nzd {K B σ : Type} [Field K] [CommRing B] [Algebra K B] (y : σ → B)
    (h : (MvPolynomial.eval₂Hom (algebraMap K B) y : MvPolynomial σ K →+* B).Etale) (j : σ) :
    ∀ (a : ℕ) (ω : Om K B a), y j • ω = 0 → ω = 0 := by sorry
