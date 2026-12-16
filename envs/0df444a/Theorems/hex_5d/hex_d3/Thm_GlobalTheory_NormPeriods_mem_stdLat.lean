-- Prove2me | Theorems.hex_5d.hex_d3.Thm_GlobalTheory_NormPeriods_mem_stdLat
-- name    : GlobalTheory.NormPeriods.mem_stdLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:12:10.390665+00:00
-- url     : https://prove2.me/theorems/5dd30788-be64-5b50-b1cd-57fd47562f15
-- title:
--   Norm Periods: mem std Lat
-- statement:
--   The Norm Periods construction uses the mem std Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPeriodMapExists.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPeriodMapExists.lean#L84-L87

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_0e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCInfOfIsDualRiemann
import Definitions.hex_3e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymTranslate
import Definitions.hex_92.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithm
import Definitions.hex_6f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamily
import Definitions.hex_6b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticLocalLatticeBasis
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_0e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPeriodMapExists
import Theorems.hex_63.hex_83.Thm_GlobalTheory_DefiniteData_mem_stdLat
import Theorems.hex_44.hex_d7.Thm_GlobalTheory_ZCount_mem_stdLat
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
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat transl IsFactor IsMetric)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Real CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionForm
open Filter Topology GlobalTheory.HermFrame GlobalTheory.ShFam.Hor.LogCh
open scoped ComplexOrder
open GlobalTheory GlobalTheory.NormPeriods
variable {g : ℕ}

theorem GlobalTheory.NormPeriods.mem_stdLat {l : Fl g} : l ∈ stdLat g ↔ ∃ m : Fin g ⊕ Fin g → ℤ, l = fun i => (m i : ℝ) := by sorry
