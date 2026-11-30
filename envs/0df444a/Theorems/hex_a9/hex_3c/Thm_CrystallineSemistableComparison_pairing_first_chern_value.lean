-- Prove2me | Theorems.hex_a9.hex_3c.Thm_CrystallineSemistableComparison_pairing_first_chern_value
-- name    : CrystallineSemistableComparison.pairing_first_chern_value
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:00:54.284169+00:00
-- url     : https://prove2.me/theorems/a93c80e4-bacc-5713-a293-17a94583b759
-- title:
--   Crystalline Semistable Comparison: pairing first chern value
-- statement:
--   The Crystalline Semistable Comparison construction uses the pairing first chern value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/PairingFirstChernValue.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/PairingFirstChernValue.lean#L56-L65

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

theorem CrystallineSemistableComparison.pairing_first_chern_value (HX : XLaws Y E β β₁ Fm) {M : Model l K} (hM : G M) (a : D.Ch M) (L : X.Ln M) (v : M.T 2)
    (y : I.D M 2) (hv : X.c1T L v) (hy : X.c1D L y) (f : Module.Dual C.K₀ (I.D M 2)) :
    (l : C.C) ^ Fm.k * C.c R.t * delta hF hC Fm a 2 (E.e a 2 v) f = C.k (f y) := by sorry
