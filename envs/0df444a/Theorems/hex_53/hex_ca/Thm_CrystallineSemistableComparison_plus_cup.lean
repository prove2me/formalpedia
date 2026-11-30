-- Prove2me | Theorems.hex_53.hex_ca.Thm_CrystallineSemistableComparison_plus_cup
-- name    : CrystallineSemistableComparison.plus_cup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:00:50.58303+00:00
-- url     : https://prove2.me/theorems/53ca6f59-ea29-5c11-9df3-ea2945065175
-- title:
--   Crystalline Semistable Comparison: plus cup
-- statement:
--   The Crystalline Semistable Comparison construction uses the plus cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/PairingFirstChernValue.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/PairingFirstChernValue.lean#L23-L44

import Mathlib
import Definitions.hex_f1.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_FirstChernClassUnique
import Definitions.hex_fc.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PeriodMapZEqCast
import Definitions.hex_66.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_Imports
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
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
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R} {C : PerC R} {I : Iso l K C.K₀} {β : BMap G D} {β₁ : BPhi β}
variable (hF : R.Facts) (hC : C.Facts) (Fm : FMap G C I D β₁.pull) (hL : D.Laws G) (E : EMap G D)
  {X : XEnd I} {Y : XMid D X}
include hL

theorem CrystallineSemistableComparison.plus_cup (HX : XLaws Y E β β₁ Fm) {M : Model l K} (hM : G M) (a : D.Ch M) {i j : ℕ} (x : M.T i) (y : M.T j)
    (z : M.T (i + j)) (hz : M.CupT x y z) {m m' : ℕ} (b : Module.Basis (Fin m) C.K₀ (I.D M i))
    (b' : Module.Basis (Fin m') C.K₀ (I.D M j)) (f : Module.Dual C.K₀ (I.D M (i + j))) :
    delta hF hC Fm a (i + j) (E.e a (i + j) z) f = ∑ s, ∑ s', delta hF hC Fm a i (E.e a i x) (b.coord s) *
      delta hF hC Fm a j (E.e a j y) (b'.coord s') * C.k (f (X.cupD M i j (b s) (b' s'))) := by sorry
