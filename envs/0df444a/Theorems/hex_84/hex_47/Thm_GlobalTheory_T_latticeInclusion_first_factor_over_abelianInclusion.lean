-- Prove2me | Theorems.hex_84.hex_47.Thm_GlobalTheory_T_latticeInclusion_first_factor_over_abelianInclusion
-- name    : GlobalTheory.T.latticeInclusion_first_factor_over_abelianInclusion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:24:57.273482+00:00
-- url     : https://prove2.me/theorems/84478e9b-bcbf-5377-bbd6-9112443f6e25
-- title:
--   T: lattice Inclusion first factor over abelian Inclusion
-- statement:
--   The T construction uses the lattice Inclusion first factor over abelian Inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInclusionFirstFactorOverAbelianInclusionStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInclusionFirstFactorOverAbelianInclusionStatement.lean#L11-L12

import Mathlib
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInclusionFirstFactorOverAbelianInclusion
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInclusionFirstFactorOverAbelianInclusionStatement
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

theorem GlobalTheory.T.latticeInclusion_first_factor_over_abelianInclusion : ∀ (R : Type) [CommRing R] [IsDomain R] (D D₁ D₂ : DegPre R) (p₁ : D.P.A ⟶ D₁.P.A) (p₂ : D.P.A ⟶ D₂.P.A) (q₁ : D.X →+ D₁.X) (q₂ : D.X →+ D₂.X), IsSumDeg D D₁ D₂ p₁ p₂ q₁ q₂ → ∀ (i₁ : D₁.P.A ⟶ D.P.A) (j₁ : D₁.X →+ D.X), i₁ ≫ p₁ = 𝟙 _ → i₁ ≫ p₂ = toUnit _ ≫ η[D₂.P.A] → (∀ y, q₁ (j₁ y) = y) → (∀ y, q₂ (j₁ y) = 0) → ∀ y, D.c (j₁ y) = D₁.c y ≫ i₁ := by sorry
