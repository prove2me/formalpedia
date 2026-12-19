-- Prove2me | Theorems.hex_c6.hex_37.Thm_CrystallineSemistableComparison_Pb_Kap_fil_lev_pf
-- name    : CrystallineSemistableComparison.Pb.Kap.fil_lev_pf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:41:29.745289+00:00
-- url     : https://prove2.me/theorems/c6373785-0b75-5586-9d3d-2fd292f49aac
-- title:
--   Kap: fil lev pf
-- statement:
--   The Kap construction uses the fil lev pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/fil_lev.lean#L44-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/fil_lev.lean#L44-L75

import Mathlib
import Definitions.hex_20.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_CrystallineFirstChernLevelCompat
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_16.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_fil_lev
import Theorems.hex_97.hex_30.Thm_period_ring_base_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 6000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {m : ℕ} {L : Lev (per l K) m} (hL : L.Good)
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c)) (M : Model l K) (s : ℕ)
set_option maxHeartbeats 1600000

theorem CrystallineSemistableComparison.Pb.Kap.fil_lev_pf [FiniteDimensional ℚ_[l] K] (hM : M.Sm) (U : Cov M.q) (hU : ∀ α, U.d α + m ≤ s) (hs : m ≤ s) {j : ℕ}
    (x : ∀ n, M.Hc false n j) (hx : (chainOf hL M s (qb_le hL M s) (rHof d hc M s)).Comp x)
    (f : Module.Dual K (HdR M.q j) →+ L.B) (hf : (chainOf hL M s (qb_le hL M s) (rHof d hc M s)).Rho x f) (N r : ℕ) (hN : N ≤ s)
    (hfil : ∀ n, x n ∈ B.HcFil (B.schFn M.p) (okToOC l K) false n N j) (φ : Module.Dual K (HdR M.q j))
    (hφ : ∀ h ∈ FilR M.q j (r + 1), φ h = 0) : f φ ∈ pdP L.γB (N - r) := by sorry
