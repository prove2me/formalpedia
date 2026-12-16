-- Prove2me | Theorems.hex_6f.hex_7d.Thm_GlobalTheory_TwU_XiTwo_isReps_image
-- name    : GlobalTheory.TwU.XiTwo.isReps_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:11:07.169728+00:00
-- url     : https://prove2.me/theorems/6f7d082b-7334-533c-ba00-1817de91a92f
-- title:
--   Xi Two: is Reps image
-- statement:
--   The Xi Two construction uses the is Reps image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RepsOfEqImage.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RepsOfEqImage.lean#L50-L58

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Definitions.hex_18.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRepsImage
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RepsOfEqImage
import Theorems.hex_88.hex_6c.Thm_GlobalTheory_RepresentativesImage_isReps_image
import Theorems.hex_60.hex_2c.Thm_GlobalTheory_TwU_KerMove_isReps_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.XiTwo
open Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [DecidableEq W]
  (H : Sesq V) (α : V → ℂ) (H₁ : Sesq W) (α₁ : W → ℂ) (T : V ≃+ W)
omit [Module ℂ V] [Module ℂ W]

theorem GlobalTheory.TwU.XiTwo.isReps_image {Λ₁ Λ₂ : AddSubgroup V} {M₁ M₂ : AddSubgroup W} {S : Finset V} (hS : IsReps Λ₁ Λ₂ S)
    (h1 : ∀ x, T x ∈ M₁ ↔ x ∈ Λ₁) (h2 : ∀ x, T x ∈ M₂ ↔ x ∈ Λ₂) : IsReps M₁ M₂ (S.image T) := by sorry
