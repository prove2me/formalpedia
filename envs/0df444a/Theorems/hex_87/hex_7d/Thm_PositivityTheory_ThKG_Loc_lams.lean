-- Prove2me | Theorems.hex_87.hex_7d.Thm_PositivityTheory_ThKG_Loc_lams
-- name    : PositivityTheory.ThKG.Loc.lams
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:22.406631+00:00
-- url     : https://prove2.me/theorems/877df28e-e1f6-5582-8ff3-a293f9679c69
-- title:
--   Loc: lams
-- statement:
--   The Loc construction uses the lams property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/Cross.lean#L48-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/Cross.lean#L48-L90

import Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
import Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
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
variable {n d n₁ d₁ n₂ n₃ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {X₂ : Spc F E n₂} {X₃ : Spc F E n₃}
variable {B : Base F E} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type} [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)]
  {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] {Q₁ : Pl F → Type} [∀ v, AddCommGroup (Q₁ v)] [∀ v, Module ℂ (Q₁ v)]
  {M : Model σ X W} {om : Rep σ X W} {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {M₂ : Model σ X₂ W} {om₂ : Rep σ X₂ W} {pi₂ : SInf F (Fin n₂ × Fin d) →ₗ[ℂ] P} {p₂ : ∀ v, Fl F v n₂ d →ₗ[ℂ] Q v}
  {M₁ : Model σ X₁ W₁} {om₁ : Rep σ X₁ W₁} {pi₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁} {p₁ : ∀ v, Fl F v n₁ d₁ →ₗ[ℂ] Q₁ v}
  {M₃ : Model σ X₃ W₁} {om₃ : Rep σ X₃ W₁} {pi₃ : SInf F (Fin n₃ × Fin d₁) →ₗ[ℂ] P₁} {p₃ : ∀ v, Fl F v n₃ d₁ →ₗ[ℂ] Q₁ v}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)} {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ}
  {Ev : Fn F n d → Fn F n₁ d₁} {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}

theorem PositivityTheory.ThKG.Loc.lams (s : Side B M om pi p S) (s₁ : Side B M₁ om₁ pi₁ p₁ S₁) (b : Br B M om M₁ om₁ H' χ r S S₁ Ev L Λ)
    (j : Inj B M₁ om₁ pi₁ p₁ S₁) (pt : Pt B M S pi₁ p₁ L Λ) (c : Cross B M₂ om₂ M om pi₂ p₂ pi p)
    (c₁ : Cross B M₃ om₃ M₁ om₁ pi₃ p₃ pi₁ p₁) {i₀ i₁ r₁ r₂ : ℕ} (hH : H'.IsAdapted σ B W W₁ i₀ i₁) (hW : W₁.IsSkew σ B r₁ r₂) :
    ∃ (li : P →ₗ[ℂ] P₁) (lf : ∀ v, Q v →ₗ[ℂ] Q₁ v), (∀ f ∈ M.Pol B.ψ B.emb, li (pi f) = pi₁ (L f)) ∧
      (∀ v, ∀ x ∈ S v, lf v (p v x) = p₁ v (Λ v x)) ∧ IsArchimedeanLocalEquivariantMap B M₂ M₃ om₂ om₃ H' χ r pi₂ pi₃ li ∧
      ∀ v, IsFiniteLocalEquivariantMap om₂ om₃ H' v χ r (p₂ v) (p₃ v) (lf v) := by sorry
