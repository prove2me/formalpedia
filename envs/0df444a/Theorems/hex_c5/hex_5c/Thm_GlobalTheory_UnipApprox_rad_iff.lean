-- Prove2me | Theorems.hex_c5.hex_5c.Thm_GlobalTheory_UnipApprox_rad_iff
-- name    : GlobalTheory.UnipApprox.rad_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:15:50.714421+00:00
-- url     : https://prove2.me/theorems/c55c1780-50e4-5765-948b-d7f8ddfa95ac
-- title:
--   Unip Approx: rad iff
-- statement:
--   The Unip Approx construction uses the rad iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L272-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L272-L304

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.UnipApprox.rad_iff {s : A →+* A} {J K e g : Matrix n n A} (hs : ∀ a, s (s a) = a) (hJ : cT s J = J)
    (hJK : J * K = 1) (he : e * e = e) (W : Submodule A (n → A)) (hW : ∀ x, x ∈ W ↔ e *ᵥ x = x)
    (hg : cT s g * J * g = J) :
    ((∀ x ∈ W, (g - 1) *ᵥ x = 0) ∧ (∀ y ∈ {y | ∀ x ∈ W, hform s J x y = 0}, (g - 1) *ᵥ y ∈ W) ∧
      ∀ y, (g - 1) *ᵥ y ∈ {y | ∀ x ∈ W, hform s J x y = 0}) ↔ Cond (adj s J K) e g := by sorry
