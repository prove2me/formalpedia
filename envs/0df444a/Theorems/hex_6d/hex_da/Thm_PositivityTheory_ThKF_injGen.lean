-- Prove2me | Theorems.hex_6d.hex_da.Thm_PositivityTheory_ThKF_injGen
-- name    : PositivityTheory.ThKF.injGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:36:22.341072+00:00
-- url     : https://prove2.me/theorems/6dda64a2-fbb9-540b-9230-49197a08b0cd
-- title:
--   Th KF: inj Gen
-- statement:
--   The Th KF construction uses the inj Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean#L72-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean#L72-L175

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_16.hex_4f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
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
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem PositivityTheory.ThKF.injGen (hO : ArchOp) (hLie : ArchLie) (hQ : ArchUniq) (hp : IsPair B M χX χW om r s r' s') {𝓒} (hc : Cls0 M om 𝓒)
    (S : ∀ v : Pl F, Submodule ℂ ((Fin n × Fin d → Fv F v) → ℂ)) (hS : ∀ v, S v ≤ SB _)
    (h𝓒 : ∀ (f : SInf F (Fin n × Fin d)) φ, (∀ v, φ v ∈ S v) → (∀ᶠ v in cofinite, φ v = M.vac v) → pure f φ ∈ 𝓒)
    {P : Type} [AddCommGroup P] [Module ℂ P] (p : SInf F (Fin n × Fin d) →ₗ[ℂ] P)
    {Pf : Pl F → Type} [∀ v, AddCommGroup (Pf v)] [∀ v, Module ℂ (Pf v)] (pf : ∀ v, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] Pf v)
    (kill : ∀ f ∈ M.Pol B.ψ B.emb, ∀ φ, (∀ v, φ v ∈ S v) → (∀ᶠ v in cofinite, φ v = M.vac v) →
      (p f = 0 ∨ ∃ v, pf v (φ v) = 0) → M.I om (pure f φ) = 0)
    (irrF : ∀ v, ∀ N : Submodule ℂ (Pf v), (∀ h ∈ UAt σ W (evFin F v), ∀ x ∈ S v, ∀ x₁ ∈ S v,
      Acts (evFin F v) (om (1, h)) x x₁ → pf v x ∈ N → pf v x₁ ∈ N) → N = ⊥ ∨ N = ⊤)
    (irrI : ∀ N : Submodule ℂ P,
      (∀ γ ∈ Lines σ W, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F _,
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ → p f ∈ N → p f₁ ∈ N) →
      (∀ k ∈ KInf σ W B.emb, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F _,
        Acts (evI F) (om (1, k)) f f₁ → p f ∈ N → p f₁ ∈ N) → N = ⊥ ∨ N = ⊤)
    {f} (hf : f ∈ M.Pol B.ψ B.emb) {φ} (h1 : ∀ v, φ v ∈ S v) (h2 : ∀ᶠ v in cofinite, φ v = M.vac v)
    (pf0 : p f ≠ 0) (pφ : ∀ v, pf v (φ v) ≠ 0) (h0 : M.I om (pure f φ) = 0) :
    ∀ g ∈ M.Pol B.ψ B.emb, ∀ ψ, (∀ v, ψ v ∈ S v) → (∀ᶠ v in cofinite, ψ v = M.vac v) → M.I om (pure g ψ) = 0 := by sorry
