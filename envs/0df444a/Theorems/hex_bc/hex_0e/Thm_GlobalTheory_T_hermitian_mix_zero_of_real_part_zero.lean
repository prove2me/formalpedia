-- Prove2me | Theorems.hex_bc.hex_0e.Thm_GlobalTheory_T_hermitian_mix_zero_of_real_part_zero
-- name    : GlobalTheory.T.hermitian_mix_zero_of_real_part_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:03.878512+00:00
-- url     : https://prove2.me/theorems/bc0e62c2-ee95-5472-b90a-e59769d325cb
-- title:
--   T: hermitian mix zero of real part zero
-- statement:
--   The T construction uses the hermitian mix zero of real part zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMixZeroOfRealPartZeroStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMixZeroOfRealPartZeroStatement.lean#L14-L15

import Mathlib
import Definitions.hex_79.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMixZeroOfRealPartZero
import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_b2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMixZeroOfRealPartZeroStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_mix_zero_of_real_part_zero : ∀ (d : ℕ) (A M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ), A.IsHermitian → (∀ ξ : V (d + 1), (∑ j, ∑ l, ξ j * M j l * starRingEnd ℂ (ξ l)).re = 0) → mix d A M = 0 := by sorry
