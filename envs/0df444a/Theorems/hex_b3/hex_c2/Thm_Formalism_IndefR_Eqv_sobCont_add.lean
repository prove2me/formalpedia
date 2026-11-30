-- Prove2me | Theorems.hex_b3.hex_c2.Thm_Formalism_IndefR_Eqv_sobCont_add
-- name    : Formalism.IndefR.Eqv.sobCont_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:21:13.429755+00:00
-- url     : https://prove2.me/theorems/b3c2b7a7-d767-597d-9ff3-e436bda32a2e
-- title:
--   Eqv: sob Cont add
-- statement:
--   The Eqv construction uses the sob Cont add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IoUniq.lean#L22-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IoUniq.lean#L22-L53

import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_d7.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IoUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Lie : Set (Matrix (Fin n) (Fin n) ℂ)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem Formalism.IndefR.Eqv.sobCont_add {ℓ₁ ℓ₂ : H →ₗ[ℂ] ℂ} (h₁ : Sobolev₂ Lie σ ℓ₁) (h₂ : Sobolev₂ Lie σ ℓ₂) :
    Sobolev₂ Lie σ (ℓ₁ + ℓ₂) := by sorry
