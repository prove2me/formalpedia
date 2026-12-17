-- Prove2me | Theorems.hex_91.hex_10.Thm_GlobalTheory_IndexIdeal_exists_isFrame
-- name    : GlobalTheory.IndexIdeal.exists_isFrame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:53:13.690716+00:00
-- url     : https://prove2.me/theorems/911044ab-86c7-519f-a3a7-6e14f81f19bd
-- title:
--   Index Ideal: exists is Frame
-- statement:
--   The Index Ideal construction uses the exists is Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L269-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L269-L280

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_a6.hex_42.Thm_GlobalTheory_CompHt_exists_isFrame
import Theorems.hex_dd.hex_8e.Thm_GlobalTheory_ConormalFrame_exists_isFrame
import Theorems.hex_94.hex_42.Thm_GlobalTheory_Conormal_exists_isFrame
import Theorems.hex_5b.hex_22.Thm_GlobalTheory_FramePull_exists_isFrame
import Theorems.hex_1a.hex_be.Thm_GlobalTheory_LN_Frames_exists_isFrame
import Theorems.hex_bd.hex_6f.Thm_GlobalTheory_SS_exists_isFrame
import Theorems.hex_7a.hex_a9.Thm_GlobalTheory_ToSplit_exists_isFrame
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame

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
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K] [IsAlgClosed C] [CharZero C]
  (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C)

theorem GlobalTheory.IndexIdeal.exists_isFrame (T : PAT H (Sp (𝓞 K))) (κ : Type) [Fintype κ]
    (h : 2 * T.g = Fintype.card κ * Module.finrank ℚ E) : letI := H.starRing
    ∃ f : (κ → ℤ_[ℓ] ⊗[ℤ] 𝓞 E) ≃ₗ[ℤ_[ℓ]] (patPoint hv ε i T).T, IsFrame (patPoint hv ε i T) f := by sorry
