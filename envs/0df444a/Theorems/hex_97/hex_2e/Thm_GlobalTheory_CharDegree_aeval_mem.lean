-- Prove2me | Theorems.hex_97.hex_2e.Thm_GlobalTheory_CharDegree_aeval_mem
-- name    : GlobalTheory.CharDegree.aeval_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:25:12.307138+00:00
-- url     : https://prove2.me/theorems/972ec585-4678-5c10-b297-bf556f46f6eb
-- title:
--   Char Degree: aeval mem
-- statement:
--   The Char Degree construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharClassGradedDegree.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharClassGradedDegree.lean#L22-L28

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

theorem GlobalTheory.CharDegree.aeval_mem {A σ : Type} [CommRing A] [Algebra ℚ A] (𝒜 : ℕ → Submodule ℚ A) [SetLike.GradedMonoid 𝒜]
    (w : σ → ℕ) (x : σ → A) (hx : ∀ i, x i ∈ 𝒜 (w i)) {P : MvPolynomial σ ℚ} {j : ℕ}
    (hP : P.IsWeightedHomogeneous w j) : aeval x P ∈ 𝒜 j := by sorry
