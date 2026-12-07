-- Prove2me | Theorems.hex_9c.hex_bd.Thm_GlobalTheory_CxForm_eq_algebraMap_of_isType_zero
-- name    : GlobalTheory.CxForm.eq_algebraMap_of_isType_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:25:31.583631+00:00
-- url     : https://prove2.me/theorems/9cbd151a-6b88-59ec-92d2-46c379ce6a2b
-- title:
--   Cx Form: eq algebra Map of is Type zero
-- statement:
--   The Cx Form construction uses the eq algebra Map of is Type zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealZeroFormEqSmoothFunction.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealZeroFormEqSmoothFunction.lean#L18-L38

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_82.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealZeroFormEqSmoothFunction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.eq_algebraMap_of_isType_zero {n : ℕ} {a : Alt n} (h₁ : IsType 0 0 a) (h₂ : IsReal a) :
    a = algebraMap ℂ (Alt n) (((bas n).repr a ∅).re : ℂ) := by sorry
