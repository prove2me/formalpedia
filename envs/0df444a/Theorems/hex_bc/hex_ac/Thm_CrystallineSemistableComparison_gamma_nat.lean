-- Prove2me | Theorems.hex_bc.hex_ac.Thm_CrystallineSemistableComparison_gamma_nat
-- name    : CrystallineSemistableComparison.gamma_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:32.669136+00:00
-- url     : https://prove2.me/theorems/bcacf96f-b8ae-53e2-a0c5-b09b82084898
-- title:
--   Crystalline Semistable Comparison: gamma nat
-- statement:
--   The Crystalline Semistable Comparison construction uses the gamma nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/GammaKey.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/GammaKey.lean#L71-L78

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
import Definitions.hex_fb.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_HomApply
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R}
variable (hF : R.Facts) (β : BMap G D) (κ : PMap G D)

theorem CrystallineSemistableComparison.gamma_nat {M N : Model l K} {u : M.X ⟶ N.X} {hu : u ≫ N.p = M.p} {a : D.Ch M} {b : D.Ch N}
    (m : D.Mo u hu a b) (hM : G M) (hN : G N) (j : ℕ) (y : (D.A b).N j) (φ : Module.Dual K (HdR M.q j)) :
    gamma hF β κ a j (D.pullA m j y) φ =
      gamma hF β κ b j y (φ ∘ₗ pullR j (Model.genMap u hu) (Model.genMap_q u hu)) := by sorry
