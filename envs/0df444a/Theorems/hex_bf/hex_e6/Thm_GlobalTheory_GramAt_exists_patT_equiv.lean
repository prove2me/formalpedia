-- Prove2me | Theorems.hex_bf.hex_e6.Thm_GlobalTheory_GramAt_exists_patT_equiv
-- name    : GlobalTheory.GramAt.exists_patT_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T13:16:42.529907+00:00
-- url     : https://prove2.me/theorems/bfe6d8d3-8760-5061-be3e-9e9b31f10daf
-- title:
--   Gram At: exists pat T equiv
-- statement:
--   The Gram At construction uses the exists pat T equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleGramRelationsBlocksOrthogonal.lean#L175-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleGramRelationsBlocksOrthogonal.lean#L175-L206

import Mathlib
import Definitions.hex_ee.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushEquivPolPull
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GramAt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}

theorem GlobalTheory.GramAt.exists_patT_equiv {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
    [Algebra O C] [IsAlgClosed C] [CharZero C] (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C) {C' : Type} [Field C']
    {v' : Valuation C' ℝ≥0} {O' : Type} [CommRing O'] [Algebra O' C'] [IsAlgClosed C'] [CharZero C']
    (hv' : v'.Integers O') (ε' : Eps ℓ C') (i' : K →+* C') : letI := H.starRing
    ∃ e : ∀ T : PAT H (Sp (𝓞 K)), (patPoint hv ε i T).T ≃ₗ[ℤ_[ℓ]] (patPoint hv' ε' i' T).T,
      (∀ T a t, e T ((patPoint hv ε i T).actT a t) = (patPoint hv' ε' i' T).actT a (e T t)) ∧
      ∀ (T T' : PAT H (Sp (𝓞 K))) (f : T.t.G ⟶ T'.t.G) (hf : Serre.IsLinearHom T.t.act T'.t.act f) (t),
        e T' (patT hv ε i hf t) = patT hv' ε' i' hf (e T t) := by sorry
