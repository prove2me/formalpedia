-- Prove2me | Theorems.hex_da.hex_b4.Thm_PositivityTheory_ThKG_Loc_bump_pt
-- name    : PositivityTheory.ThKG.Loc.bump_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:56:48.671008+00:00
-- url     : https://prove2.me/theorems/dab4749e-db5d-585f-8fa7-72656562963e
-- title:
--   Loc: bump pt
-- statement:
--   The Loc construction uses the bump pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/MemPolData.lean#L125-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/MemPolData.lean#L125-L143

import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {Y : Spc F E n} {W : Spc F E d} {Y₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
  {M : Model σ Y W} {om : Rep σ Y W} {M₁ : Model σ Y₁ W₁} {om₁ : Rep σ Y₁ W₁} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)} {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {Ev : Fn F n d → Fn F n₁ d₁}
  {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}
variable {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] {Q₁ : Pl F → Type} [∀ v, AddCommGroup (Q₁ v)] [∀ v, Module ℂ (Q₁ v)]
  {pi₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁} {p₁ : ∀ v, Fl F v n₁ d₁ →ₗ[ℂ] Q₁ v}

theorem PositivityTheory.ThKG.Loc.bump_pt {χX χW : Chr F E} {r s r' s' : ℕ} (H : Hyp) (hp : IsPair B M₁ χX χW om₁ r s r' s') (s₁ : Side B M₁ om₁ pi₁ p₁ S₁)
    (dn : Dense (M.Pol B.ψ B.emb : Set (SInf F (Fin n × Fin d)))) (pol : ∀ f ∈ M.Pol B.ψ B.emb, L f ∈ M₁.Pol B.ψ B.emb)
    (nz : ∃ (f : SInf F _) (φ : _), admitted M₁ S₁ φ ∧ M₁.I om₁ (pure f φ) ≠ 0)
    (bump : ∀ l : SInf F _ →L[ℂ] ℂ, l ≠ 0 →
      (∀ g ∈ UAt σ Y₁ (evI F), ∀ f f₁ : SInf F _, Acts (evI F) (om₁ (g, 1)) f f₁ → l f₁ = l f) → ∃ f, l (L f) ≠ 0) :
    ∃ f ∈ M.Pol B.ψ B.emb, pi₁ (L f) ≠ 0 := by sorry
