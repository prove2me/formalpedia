-- Prove2me | Theorems.hex_cf.hex_67.Thm_GlobalTheory_VdmCoeff_pexp_injective
-- name    : GlobalTheory.VdmCoeff.pexp_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:52:40.086973+00:00
-- url     : https://prove2.me/theorems/cf672bf3-2bfe-5e01-b9c4-c4d6ddd09f9c
-- title:
--   Vdm Coeff: pexp injective
-- statement:
--   The Vdm Coeff construction uses the pexp injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeWeightedRootProductSum.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeWeightedRootProductSum.lean#L71-L74

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_FlagFormDeg_apolar_X_mul
import Theorems.hex_c7.hex_6e.Thm_GlobalTheory_FlagFormDeg_apolar_monomial
import Theorems.hex_35.hex_95.Thm_GlobalTheory_FlagFormDeg_apolar_sum_left
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory.FlagFormDeg (apolar apolar_monomial apolar_X_mul apolar_sum_left)
open GlobalTheory GlobalTheory.VdmCoeff
variable {ι : Type} [Fintype ι] {r : ι → ℕ}

theorem GlobalTheory.VdmCoeff.pexp_injective : Function.Injective (pexp (r := r)) := by sorry
