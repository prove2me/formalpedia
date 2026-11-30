-- Prove2me | Theorems.hex_cd.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_isDegOn_of_tens_neg_one
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.isDegOn_of_tens_neg_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:04.670271+00:00
-- url     : https://prove2.me/theorems/cd5948c5-c7b0-5855-b01f-81760608eb03
-- title:
--   Root Ht: is Deg On of tens neg one
-- statement:
--   The Root Ht construction uses the is Deg On of tens neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagLineDegreeFormula.lean#L165-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagLineDegreeFormula.lean#L165-L202

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_42.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedDegreeFormulaStatement
import Definitions.hex_1f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExistStatement
import Definitions.hex_15.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGenericStatement
import Definitions.hex_f3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZeroStatement
import Definitions.hex_a6.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlagStatement
import Definitions.hex_5d.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianLineMetricBoundStatement
import Definitions.hex_69.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBoundStatement
import Definitions.hex_08.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormulaStatement
import Definitions.hex_7b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbeddingStatement
import Definitions.hex_99.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbeddingStatement
import Definitions.hex_13.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLiftStatement
import Definitions.hex_e7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndepStatement
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLineDegreeFormula
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt
open GroundTheory.Heights₂.Heights
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω}

theorem GlobalTheory.CompanionTheory.Ar.RootHt.isDegOn_of_tens_neg_one {Λ : Lat ξ Ω} (hΛ : ∀ p, ∃ t, Λ.IsGenAt p t) {a : K → ℤ} {e₀ : Ω}
    (h : (Lat.tens (fun _ : Unit => Λ) fun _ => -1).IsDegOn Set.univ y a e₀) :
    Λ.IsDegOn Set.univ y (-a) e₀⁻¹ := by sorry
