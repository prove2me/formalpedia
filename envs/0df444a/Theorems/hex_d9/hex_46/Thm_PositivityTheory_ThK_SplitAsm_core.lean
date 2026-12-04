-- Prove2me | Theorems.hex_d9.hex_46.Thm_PositivityTheory_ThK_SplitAsm_core
-- name    : PositivityTheory.ThK.SplitAsm.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:14:33.850116+00:00
-- url     : https://prove2.me/theorems/d946e963-5e42-55ee-af0d-64a7af0edae5
-- title:
--   Split Asm: core
-- statement:
--   The Split Asm construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L33-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L33-L123

import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitAsm
import Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open PositivityTheory.KCo PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict PositivityTheory.ThK ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
attribute [local instance] PositivityTheory.ThK.SplitAsm.measFv
attribute [local instance] PositivityTheory.ThK.SplitAsm.borelFv

theorem PositivityTheory.ThK.SplitAsm.core (hAU : ActsUniq) (v : Pl F) (G : Geo σ a a') (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (ν α β : (Fv F v)ˣ →* ℂˣ) (I : Submodule ℂ (GL (Fin (a + a')) (Fv F v) → ℂ))
    (f : (Matrix (Fin a) (Fin (a + a')) (Fv F v) → ℂ) → GL (Fin (a + a')) (Fv F v) → ℂ)
    (f' : (Matrix (Fin a') (Fin (a + a')) (Fv F v) → ℂ) → GL (Fin (a + a')) (Fv F v) → ℂ)
    (hlin : ∀ Φ ∈ SB _, ∀ Φ₁ ∈ SB _, ∀ c : ℂ, f (Φ + c • Φ₁) = f Φ + c • f Φ₁)
    (hlin' : ∀ Φ ∈ SB _, ∀ Φ₁ ∈ SB _, ∀ c : ℂ, f' (Φ + c • Φ₁) = f' Φ + c • f' Φ₁)
    (hmem : ∀ Φ ∈ SB _, f Φ ∈ I) (hmem' : ∀ Φ ∈ SB _, f' Φ ∈ I)
    (hinv : ∀ Φ ∈ SB _, ∀ g, f (omA ν β g 1 Φ) = f Φ) (hinv' : ∀ Φ ∈ SB _, ∀ g, f' (omB ν α g 1 Φ) = f' Φ)
    (heq : ∀ Φ ∈ SB _, ∀ h₁, f (omA ν β 1 h₁ Φ) = rtr h₁ (f Φ))
    (heq' : ∀ Φ ∈ SB _, ∀ h₁, f' (omB ν α 1 h₁ Φ) = rtr h₁ (f' Φ))
    (hon : ∀ y ∈ I, ∃ Φ ∈ SB _, f Φ = y) (hon' : ∀ y ∈ I, ∃ Φ ∈ SB _, f' Φ = y) (hnz : ∃ Φ ∈ SB _, f Φ ≠ 0)
    (hirr : ∀ N : Submodule ℂ (GL (Fin (a + a')) (Fv F v) → ℂ), N ≤ I → (∀ h₁, ∀ y ∈ N, rtr h₁ y ∈ N) → N = ⊥ ∨ N = I)
    (ι : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a) (Fin (a + a')) (Fv F v) → ℂ))
    (ι' : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a') (Fin (a + a')) (Fv F v) → ℂ))
    (hι : Set.BijOn ι (SB (Fin a × Fin (a + a') → Fv F v) : Set _) (SB (Matrix (Fin a) (Fin (a + a')) (Fv F v)) : Set _))
    (hι' : Set.BijOn ι' (SB (Fin a' × Fin (a + a') → Fv F v) : Set _) (SB (Matrix (Fin a') (Fin (a + a')) (Fv F v)) : Set _))
    (gl : UA σ G.V.J → GL (Fin a) (Fv F v)) (gl' : UA σ G.V'.J → GL (Fin a') (Fv F v))
    (hl : UA σ G.W.J → GL (Fin (a + a')) (Fv F v))
    (hRg : ∀ g ∈ UAt σ G.V (evFin F v), Reads v ι (om (g, 1)) (omA ν β (gl g) 1))
    (hRh : ∀ h ∈ UAt σ G.W (evFin F v), Reads v ι (om (1, h)) (omA ν β 1 (hl h)))
    (hRg' : ∀ g ∈ UAt σ G.V' (evFin F v), Reads v ι' (om' (g, 1)) (omB ν α (gl' g) 1))
    (hRh' : ∀ h ∈ UAt σ G.W (evFin F v), Reads v ι' (om' (1, h)) (omB ν α 1 (hl h)))
    (hhl : ∀ x, ∃ h ∈ UAt σ G.W (evFin F v), hl h = x) :
    ∃ (p : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] I) (p' : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] I),
      (∀ φ ∈ SB _, (p φ : GL (Fin (a + a')) (Fv F v) → ℂ) = f (ι φ)) ∧
      (∀ φ ∈ SB _, (p' φ : GL (Fin (a + a')) (Fv F v) → ℂ) = f' (ι' φ)) ∧
      (SB _).map p = ⊤ ∧ (SB _).map p' = ⊤ ∧ augAt om v ≤ LinearMap.ker p ∧ augAt om' v ≤ LinearMap.ker p' ∧
      (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ' ∈ SB _, ∀ φ₁ ∈ SB _, ∀ φ₁' ∈ SB _,
        Acts (evFin F v) (om (1, h)) φ φ₁ → Acts (evFin F v) (om' (1, h)) φ' φ₁' → p φ = p' φ' → p φ₁ = p' φ₁') ∧
      Nontrivial I ∧
      (∀ N : Submodule ℂ I, (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ₁ ∈ SB _,
        Acts (evFin F v) (om (1, h)) φ φ₁ → p φ ∈ N → p φ₁ ∈ N) → N = ⊥ ∨ N = ⊤) := by sorry
