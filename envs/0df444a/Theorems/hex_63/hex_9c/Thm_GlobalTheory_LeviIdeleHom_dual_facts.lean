-- Prove2me | Theorems.hex_63.hex_9c.Thm_GlobalTheory_LeviIdeleHom_dual_facts
-- name    : GlobalTheory.LeviIdeleHom.dual_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:55:17.628536+00:00
-- url     : https://prove2.me/theorems/639c9189-b39a-5175-af86-054693876ec1
-- title:
--   Levi Idele Hom: dual facts
-- statement:
--   The Levi Idele Hom construction uses the dual facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L120-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L120-L166

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviIdeleHom
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Matrix

theorem GlobalTheory.LeviIdeleHom.dual_facts {σ : E →ₐ[F] E} (hσ : ∀ e, σ (σ e) = e) {N N₁ : ℕ} {J : Matrix (Fin N) (Fin N) E}
    (hsk : ∀ i j, σ (J j i) = -J i j) {x y : Fin N → E} {ι : Matrix (Fin N) (Fin N₁) E}
    (hxx : form σ J x x = 0) (hyy : form σ J y y = 0) (hxy : form σ J x y = 1)
    (horth : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) :
    let aE := J *ᵥ (⇑σ ∘ y); let bE := -(J *ᵥ (⇑σ ∘ x))
    aE ⬝ᵥ x = 1 ∧ aE ⬝ᵥ y = 0 ∧ bE ⬝ᵥ x = 0 ∧ bE ⬝ᵥ y = 1 ∧ x ᵥ* J = ⇑σ ∘ bE ∧ y ᵥ* J = -(⇑σ ∘ aE) ∧
      aE ᵥ* ι = 0 ∧ bE ᵥ* ι = 0 := by sorry
