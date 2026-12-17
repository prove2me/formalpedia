-- Prove2me | Theorems.hex_79.hex_c1.Thm_GlobalTheory_BigCell_setIntegral_base
-- name    : GlobalTheory.BigCell.setIntegral_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:09:41.570689+00:00
-- url     : https://prove2.me/theorems/79c1cbb2-aa2e-55cb-93aa-29490baf365f
-- title:
--   Big Cell: set Integral base
-- statement:
--   The Big Cell construction uses the set Integral base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegrationDensities.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegrationDensities.lean#L32-L49

import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_68.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegrationDensities
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_2f.hex_08.Thm_GlobalTheory_MixDens_setIntegral_base
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.BigCell

theorem GlobalTheory.BigCell.setIntegral_base {ι : Type} [Fintype ι] {r : ι → ℕ} {n D : ℕ}
    (ε : Fin D ≃ Fin n ⊕ (Σ a, Low (r a))) {F : V D → ℝ} {G : V n → ℝ} {K : Set (V n)}
    (hK : MeasurableSet K) (hF : IntegrableOn F (BigCell.base ε ⁻¹' K))
    (hG : ∀ z ∈ K, ∫ u : ∀ a, Low (r a) → ℂ, F (BigCell.pt ε z u) = G z) :
    ∫ v in BigCell.base ε ⁻¹' K, F v = ∫ z in K, G z := by sorry
