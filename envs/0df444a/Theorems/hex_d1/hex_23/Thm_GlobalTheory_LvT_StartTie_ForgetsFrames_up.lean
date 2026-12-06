-- Prove2me | Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up
-- name    : GlobalTheory.LvT.StartTie.ForgetsFrames.up
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:34:46.383796+00:00
-- url     : https://prove2.me/theorems/d12356cc-dcf5-5013-83b8-9040fc0c12fd
-- title:
--   Forgets Frames: up
-- statement:
--   The Forgets Frames construction uses the up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsForgetsFrames.lean#L221-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsForgetsFrames.lean#L221-L240

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClass
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StartTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {X : Fields} {n : ℕ} {ST SG Q Q' : Finset (HeightOneSpectrum (𝓞 X.E))} {T : ℕ}
  {y y' : Ys X n} {β β' : Type} {iβ : Fintype β} {jβ : DecidableEq β} {iβ' : Fintype β'} {jβ' : DecidableEq β'}
  {Λ : β → LevFam X.E X.K n SG} {Θ : β → LevQFam X.E X.K n Q} {pref : DecoF X.E n ST SG Q → Prop}
  {Λ' : β' → LevFam X.E X.K n SG} {Θ' : β' → LevQFam X.E X.K n Q'} {pref' : DecoF X.E n ST SG Q' → Prop}
  (σ : X.K →+* ℂ) (lam : X.Tau → DomWeight n)
variable {σ lam} {e : ((stepY ST y β Λ Θ pref).Cl → Fr X.emb σ n → ℂ) ≃ₗ[ℂ]
    ((stepY ST y' β' Λ' Θ' pref').Cl → Fr X.emb σ n → ℂ)}

theorem GlobalTheory.LvT.StartTie.ForgetsFrames.up (he : ForgetsFrames σ lam e) (hy : ∀ N, y.ys N = {∅}) (b₀ : β)
    (hf : (stepY ST y β Λ Θ pref).Free) (hf' : (stepY ST y' β' Λ' Θ' pref').Free)
    (hA : (tdatY ST T y β Λ Θ pref).Ok T) (hT : (tdatY ST T y β Λ Θ pref).Tied T)
    (hA' : (tdatY ST T y' β' Λ' Θ' pref').Ok T) (hT' : (tdatY ST T y' β' Λ' Θ' pref').Tied T) (P : ST)
    (s : ∀ c, Finset ((tdatY ST T y β Λ Θ pref).lv P c)) (hs : ∀ c x, x ∈ s c ↔ (tdatY ST T y β Λ Θ pref).fv P c x = 1)
    (s' : ∀ c, Finset ((tdatY ST T y' β' Λ' Θ' pref').lv P c))
    (hs' : ∀ c x, x ∈ s' c ↔ (tdatY ST T y' β' Λ' Θ' pref').fv P c x = 1)
    {φ} (hφ : φ ∈ (stepY ST y β Λ Θ pref).Fi X.emb σ lam) :
    e (fun c => ∑ x ∈ s c, valAt (stepY ST y β Λ Θ pref) X.emb σ φ c.1 ((tdatY ST T y β Λ Θ pref).upPt P c x)) =
      fun c => ∑ x ∈ s' c,
        valAt (stepY ST y' β' Λ' Θ' pref') X.emb σ (e φ) c.1 ((tdatY ST T y' β' Λ' Θ' pref').upPt P c x) := by sorry
