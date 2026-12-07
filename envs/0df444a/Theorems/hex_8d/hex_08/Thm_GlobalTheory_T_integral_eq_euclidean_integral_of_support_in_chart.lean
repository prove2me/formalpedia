-- Prove2me | Theorems.hex_8d.hex_08.Thm_GlobalTheory_T_integral_eq_euclidean_integral_of_support_in_chart
-- name    : GlobalTheory.T.integral_eq_euclidean_integral_of_support_in_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:48.941687+00:00
-- url     : https://prove2.me/theorems/8d08659a-7e97-51bf-b163-9b9102a5721f
-- title:
--   T: integral eq euclidean integral of support in chart
-- statement:
--   The T construction uses the integral eq euclidean integral of support in chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqEuclideanIntegralOfSupportInChartStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqEuclideanIntegralOfSupportInChartStatement.lean#L8-L9

import Mathlib
import Definitions.hex_79.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChart
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChartStatement
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_eq_euclidean_integral_of_support_in_chart : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α : A.Fld) (i : A.ι) (K : Set M), A.IsForm α → IsCompact K → K ⊆ (A.e i).source → (∀ x : A.Pt, x.pt ∉ K → α x = 0) → A.integral α = ∫ v, (GlobalTheory.CxForm.dens (A.loc α i v)).re := by sorry
