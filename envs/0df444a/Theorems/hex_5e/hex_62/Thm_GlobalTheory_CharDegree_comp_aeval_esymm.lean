-- Prove2me | Theorems.hex_5e.hex_62.Thm_GlobalTheory_CharDegree_comp_aeval_esymm
-- name    : GlobalTheory.CharDegree.comp_aeval_esymm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:25:07.863946+00:00
-- url     : https://prove2.me/theorems/5e629785-db06-5e4f-8ac3-71af5efcc1d6
-- title:
--   Char Degree: comp aeval esymm
-- statement:
--   The Char Degree construction uses the comp aeval esymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharClassGradedDegree.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharClassGradedDegree.lean#L36-L48

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharClassGradedDegree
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharDegree
open MvPolynomial

theorem GlobalTheory.CharDegree.comp_aeval_esymm (r j : ℕ) (P : MvPolynomial (Fin r) ℚ) :
    homogeneousComponent j (aeval (fun i : Fin r => esymm (Fin r) ℚ (i + 1)) P) =
      aeval (fun i : Fin r => esymm (Fin r) ℚ (i + 1)) (weightedHomogeneousComponent (fun i : Fin r => (i : ℕ) + 1) j P) := by sorry
