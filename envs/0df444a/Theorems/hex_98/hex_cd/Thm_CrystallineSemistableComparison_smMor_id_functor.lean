-- Prove2me | Theorems.hex_98.hex_cd.Thm_CrystallineSemistableComparison_smMor_id_functor
-- name    : CrystallineSemistableComparison.smMor_id_functor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:06:52.39528+00:00
-- url     : https://prove2.me/theorems/98cdd16f-e6d4-527c-a350-4df9c18d253c
-- title:
--   Crystalline Semistable Comparison: sm Mor id functor
-- statement:
--   The Crystalline Semistable Comparison construction uses the sm Mor id functor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullRId.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullRId.lean#L35-L51

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.LogCris
open CrystallineSemistableComparison

theorem CrystallineSemistableComparison.smMor_id_functor {K : Type} [CommRing K] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K))
    (h : 𝟙 X ≫ p = p) : (smMor (𝟙 X) h).functor = 𝟭 _ := by sorry
