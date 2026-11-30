-- Prove2me | Theorems.hex_a7.hex_02.Thm_CrystallineSemistableComparison_geomMap_eq_id
-- name    : CrystallineSemistableComparison.geomMap_eq_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:22:36.504675+00:00
-- url     : https://prove2.me/theorems/a7022811-740e-515d-be53-65c99a1e8c62
-- title:
--   Crystalline Semistable Comparison: geom Map eq id
-- statement:
--   The Crystalline Semistable Comparison construction uses the geom Map eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullTId.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullTId.lean#L15-L19

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_c6.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullTId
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
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.geomMap_eq_id {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (f : X ⟶ X) (hf : f = 𝟙 X) (h : f ≫ p = p) :
    GlobalTheory.Et.geomMap Ω p f h = 𝟙 _ := by sorry
