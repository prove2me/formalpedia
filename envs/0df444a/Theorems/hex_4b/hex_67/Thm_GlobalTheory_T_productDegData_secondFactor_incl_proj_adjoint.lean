-- Prove2me | Theorems.hex_4b.hex_67.Thm_GlobalTheory_T_productDegData_secondFactor_incl_proj_adjoint
-- name    : GlobalTheory.T.productDegData_secondFactor_incl_proj_adjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:14:12.225484+00:00
-- url     : https://prove2.me/theorems/4b670ac3-91f1-5323-810f-40c784f20506
-- title:
--   T: product Deg Data second Factor incl proj adjoint
-- statement:
--   The T construction uses the product Deg Data second Factor incl proj adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDegDataSecondFactorInclProjAdjointStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDegDataSecondFactorInclProjAdjointStatement.lean#L11-L12

import Mathlib
import Definitions.hex_4a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegDataSecondFactorInclProjAdjoint
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_25.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegDataSecondFactorInclProjAdjointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.productDegData_secondFactor_incl_proj_adjoint : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D D₁ D₂ : DegData R I) (p₁ : D.toPre.P.A ⟶ D₁.toPre.P.A) (p₂ : D.toPre.P.A ⟶ D₂.toPre.P.A) (q₁ : D.toPre.X →+ D₁.toPre.X) (q₂ : D.toPre.X →+ D₂.toPre.X), IsSumDeg D.toPre D₁.toPre D₂.toPre p₁ p₂ q₁ q₂ → ∀ (i₂ : D₂.toPre.P.A ⟶ D.toPre.P.A) (j₂ : D₂.toPre.X →+ D.toPre.X), i₂ ≫ p₁ = toUnit _ ≫ η[D₁.toPre.P.A] → i₂ ≫ p₂ = 𝟙 _ → (∀ y, q₁ (j₂ y) = 0) → (∀ y, q₂ (j₂ y) = y) → Adj (pol D₂) (pol D) i₂ p₂ j₂ q₂ := by sorry
