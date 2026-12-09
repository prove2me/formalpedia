-- Prove2me | Theorems.hex_68.hex_92.Thm_GlobalTheory_PeriodChartChange_gram_herm
-- name    : GlobalTheory.PeriodChartChange.gram_herm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:35:54.778875+00:00
-- url     : https://prove2.me/theorems/6892cd9b-c8ef-5604-8fa9-4983ed12e563
-- title:
--   Period Chart Change: gram herm
-- statement:
--   The Period Chart Change construction uses the gram herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartTransitionDifferentiable.lean#L19-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartTransitionDifferentiable.lean#L19-L78

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_bd.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartHolomorphicOnCover
import Definitions.hex_2e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTransitionDifferentiable
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0 dflat herm)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas IsType IsReal Alt delAt dbarAt)
open GlobalTheory.ConjChart (conjCoord conjPts conjChart)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.PeriodChartChange

theorem GlobalTheory.PeriodChartChange.gram_herm (g : ℕ) (τ τ' M K : Matrix (Fin g) (Fin g) ℂ) (hτ : IsSiegel τ) (hτ' : IsSiegel τ')
    (hK : IsUnit K.det)
    (h : ∀ a b, HermFrame.form ((2 : ℂ) • τ'.map (fun t => (t.im : ℂ))) (K a) (K b) =
      HermFrame.form ((2 : ℂ) • τ.map (fun t => (t.im : ℂ))) (M *ᵥ K a) (M *ᵥ K b)) :
    ∀ s t : Fin g → ℂ, herm τ' (s ᵥ* M) (t ᵥ* M) = herm τ s t := by sorry
