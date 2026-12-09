-- Prove2me | Theorems.hex_6a.hex_6a.Thm_GlobalTheory_HorizontalChange_eventually_eq_of_rat
-- name    : GlobalTheory.HorizontalChange.eventually_eq_of_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:41:17.372169+00:00
-- url     : https://prove2.me/theorems/6a6a89fb-00f4-54db-9545-db9d16cb0469
-- title:
--   Horizontal Change: eventually eq of rat
-- statement:
--   The Horizontal Change construction uses the eventually eq of rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartTransitionHolomorphic.lean#L21-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartTransitionHolomorphic.lean#L21-L51

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_b6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCubicalStatement
import Definitions.hex_30.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTransitionHolomorphic
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_aa.hex_0a.Thm_GlobalTheory_Published_BismutKoehlerTorsionWith_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0 dflat herm flat flatOf FlatFormProps)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.HorizontalChange

theorem GlobalTheory.HorizontalChange.eventually_eq_of_rat {E J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [Fintype K]
    (F : E × (J → ℝ) → (K → ℝ)) (v₀ : E) (x₀ : J → ℝ)
    (h : ∀ᶠ Q in 𝓝 (v₀, x₀), ContinuousAt F Q ∧
      ((∀ i, ∃ r : ℚ, Q.2 i = r) → ∀ i, ∃ r : ℚ, F Q i = r)) :
    ∀ᶠ v in 𝓝 v₀, F (v, x₀) = F (v₀, x₀) := by sorry
