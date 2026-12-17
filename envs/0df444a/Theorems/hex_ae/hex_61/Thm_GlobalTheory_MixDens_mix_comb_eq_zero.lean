-- Prove2me | Theorems.hex_ae.hex_61.Thm_GlobalTheory_MixDens_mix_comb_eq_zero
-- name    : GlobalTheory.MixDens.mix_comb_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:48:20.238282+00:00
-- url     : https://prove2.me/theorems/ae615be3-3e17-5b9b-8f21-95631f65a568
-- title:
--   Mix Dens: mix comb eq zero
-- statement:
--   The Mix Dens construction uses the mix comb eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesHeightCompare.lean#L42-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesHeightCompare.lean#L42-L68

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_05.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsFormStatement
import Definitions.hex_23.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsC1DensityForLinePair
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePairExtensionCosSqBound
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAngleFormReEq
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleWeightChartFormsStatement
import Definitions.hex_6d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleChartFormsExistStatement
import Definitions.hex_b2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMixZeroOfRealPartZeroStatement
import Definitions.hex_a3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarHermitianFormLineFrameBoundStatement
import Definitions.hex_e8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixLeviFormLogStatement
import Definitions.hex_ca.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormDbarHermitianStatement
import Definitions.hex_ca.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesHeightCompare
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixDens
open GlobalTheory.Twist (resM)
open GlobalTheory.CurveDens (angleForm IsCosSq)

theorem GlobalTheory.MixDens.mix_comb_eq_zero {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hA : A.IsHermitian)
    (M₁ M₂ M₃ M₄ N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (s t : ℝ)
    (h : ∀ ξ : V (d + 1), s * ((∑ j, ∑ l, ξ j * M₁ j l * starRingEnd ℂ (ξ l)).re -
        (∑ j, ∑ l, ξ j * M₂ j l * starRingEnd ℂ (ξ l)).re) +
      t * ((∑ j, ∑ l, ξ j * M₃ j l * starRingEnd ℂ (ξ l)).re -
        (∑ j, ∑ l, ξ j * M₄ j l * starRingEnd ℂ (ξ l)).re) +
      (∑ j, ∑ l, ξ j * N j l * starRingEnd ℂ (ξ l)).re = 0) :
    s * (mix d A M₁ - mix d A M₂) + t * (mix d A M₃ - mix d A M₄) + mix d A N = 0 := by sorry
