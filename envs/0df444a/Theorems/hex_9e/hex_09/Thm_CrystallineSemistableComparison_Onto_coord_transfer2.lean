-- Prove2me | Theorems.hex_9e.hex_09.Thm_CrystallineSemistableComparison_Onto_coord_transfer2
-- name    : CrystallineSemistableComparison.Onto.coord_transfer2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:20:39.096377+00:00
-- url     : https://prove2.me/theorems/9e09c979-5047-55ef-8167-75a9fc259cf0
-- title:
--   Onto: coord transfer2
-- statement:
--   The Onto construction uses the coord transfer2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L27-L37

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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

theorem CrystallineSemistableComparison.Onto.coord_transfer2 {O : Type} [CommRing O] {X X' : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
    {q' : X' ⟶ Spec (CommRingCat.of O)} {V : X.Opens} {V' : X'.Opens} {d : ℕ} (c : Coord q V d)
    (hV' : IsAffineOpen V') (φ : Γ(X, V) →+* Γ(X', V')) (hφ : Function.Bijective φ)
    (hs : φ.comp (strV q V) = strV q' V') : Nonempty (Coord q' V' d) := by sorry
