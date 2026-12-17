-- Prove2me | Theorems.hex_70.hex_1d.Thm_GlobalTheory_IndexIdeal_exists_indexIdeal
-- name    : GlobalTheory.IndexIdeal.exists_indexIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:17:40.760377+00:00
-- url     : https://prove2.me/theorems/701d7d04-8c11-587d-870f-deec5d8b4c1f
-- title:
--   Index Ideal: exists index Ideal
-- statement:
--   The Index Ideal construction uses the exists index Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L406-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L406-L441

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndexIdeal
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap GlobalTheory.GramAt
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}

theorem GlobalTheory.IndexIdeal.exists_indexIdeal (X : CMObj H K ρ σ₁ p q) {gP : Matrix (Fin p) (Fin p) (𝓞 E)}
    {gQ : Matrix (Fin q) (Fin q) (𝓞 E)} (h : IsGram X gP gQ) : letI := H.starRing
    ∃ 𝔫 : Ideal (𝓞 E), 𝔫 * 𝔫.map (H.bar : 𝓞 E →+* 𝓞 E) = Ideal.span {gP.det * gQ.det} ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C ℝ≥0) (O : Type)
        [CommRing O] [Algebra O C] [Algebra ℤ_[ℓ] C] [Algebra ℤ_[ℓ] O] [IsScalarTower ℤ_[ℓ] O C] (hv : v.Integers O)
        (ε : Eps ℓ C) (i : K →+* C) (J : Type) [DecidableEq J] (σ : J → 𝓞 E →+* O) (hs : IsSplitting (embC C σ)) (k : J),
        HasIndex C (p + q) ((pointB hv ε i X).latTQuot hs k) (quotImage hv ε i X hs k) (𝔫.map (σ k)) := by sorry
