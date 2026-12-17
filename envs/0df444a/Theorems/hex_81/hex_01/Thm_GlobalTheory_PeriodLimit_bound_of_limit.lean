-- Prove2me | Theorems.hex_81.hex_01.Thm_GlobalTheory_PeriodLimit_bound_of_limit
-- name    : GlobalTheory.PeriodLimit.bound_of_limit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:01:50.641248+00:00
-- url     : https://prove2.me/theorems/8101e16d-5a64-5b90-b1e0-70dbef5b1738
-- title:
--   Period Limit: bound of limit
-- statement:
--   The Period Limit construction uses the bound of limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L61-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L61-L109

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartUniformConstantsHalfPolydisc
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBound
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.PeriodLimit

theorem GlobalTheory.PeriodLimit.bound_of_limit {Z : Type} (F : Filter Z) [F.NeBot] {g g' : ℕ} (G : Z → Matrix (Fin g) (Fin g) ℂ) (K : ℝ)
    (hK : ∀ᶠ z in F, ∀ u w, ‖hermForm (G z) u w‖ ≤ K * ‖u‖ * ‖w‖)
    (π : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (H' : Matrix (Fin g') (Fin g') ℂ)
    (hpos : ∀ w : Fin g' → ℂ, w ≠ 0 → 0 < (hermForm H' w w).re)
    (W : Submodule ℝ (Fin g → ℂ)) (hW : ∀ y, ∃ w ∈ W, π w = y)
    (hlim : ∀ v ∈ W, ∀ w ∈ W,
      Tendsto (fun z => (hermForm (G z) v w).im) F (𝓝 (hermForm H' (π v) (π w)).im))
    (N : Submodule ℝ (Fin g → ℝ)) (hNW : ∀ x ∈ N, realVec g x ∈ W)
    (hN : ∀ x ∈ N, ∀ w, Tendsto (fun z => hermForm (G z) (realVec g x) w) F (𝓝 0) ∧
      Tendsto (fun z => hermForm (G z) w (realVec g x)) F (𝓝 0))
    (hdim : Module.finrank ℂ (LinearMap.ker π) ≤ Module.finrank ℝ N) (v : Fin g → ℂ) :
    (hermForm H' (π v) (π v)).re ≤ K * ‖v‖ ^ 2 := by sorry
