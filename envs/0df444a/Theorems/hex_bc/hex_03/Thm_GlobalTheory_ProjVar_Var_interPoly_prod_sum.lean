-- Prove2me | Theorems.hex_bc.hex_03.Thm_GlobalTheory_ProjVar_Var_interPoly_prod_sum
-- name    : GlobalTheory.ProjVar.Var.interPoly_prod_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:12:44.334982+00:00
-- url     : https://prove2.me/theorems/bc03b0f6-3bfe-5eb9-91df-6c71966a933b
-- title:
--   Var: inter Poly prod sum
-- statement:
--   The Var construction uses the inter Poly prod sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/InterPolyProdSum.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/InterPolyProdSum.lean#L55-L69

import Mathlib
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F) {κ : Type} (Δ : κ → Y.Dv)

theorem GlobalTheory.ProjVar.Var.interPoly_prod_sum [Fintype κ] (a : Fin Y.dim → κ → ℤ) :
    Y.interPoly Δ (∏ i, ∑ x, C (a i x : ℝ) * MvPolynomial.X x) = Y.inter fun i => ∑ x, a i x • Δ x := by sorry
