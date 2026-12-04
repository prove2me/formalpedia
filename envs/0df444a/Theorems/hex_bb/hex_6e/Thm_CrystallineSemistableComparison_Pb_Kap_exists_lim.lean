-- Prove2me | Theorems.hex_bb.hex_6e.Thm_CrystallineSemistableComparison_Pb_Kap_exists_lim
-- name    : CrystallineSemistableComparison.Pb.Kap.exists_lim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:27.214073+00:00
-- url     : https://prove2.me/theorems/bb6e5683-141b-5b26-aae6-66fcbcd6dc0a
-- title:
--   Kap: exists lim
-- statement:
--   The Kap construction uses the exists lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ExistsLim.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ExistsLim.lean#L22-L54

import Mathlib
import Definitions.hex_9e.hex_1d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_FinDefs
import Definitions.hex_cd.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ExistsLim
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
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {S : LevSys R} {G : Model l K → Prop}
  {D : Dat R} {c1K : ∀ {M : Model l K}, D.Ch M → HdR M.q 2 → Prop}

theorem CrystallineSemistableComparison.Pb.Kap.exists_lim (hS : S.Good) (P : RhoSys S G D c1K) {M : Model l K} (a : D.Ch M) (hM : G M) (j : ℕ) :
    ∃ k : (D.H a).N j →+ (Module.Dual K (HdR M.q j) →+ R.P), ∀ m x f, P.ρ a j m x f → ∀ φ, (S.L m).toB (k x φ) = f φ := by sorry
