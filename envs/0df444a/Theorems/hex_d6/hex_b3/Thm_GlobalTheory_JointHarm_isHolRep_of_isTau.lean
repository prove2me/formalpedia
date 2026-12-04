-- Prove2me | Theorems.hex_d6.hex_b3.Thm_GlobalTheory_JointHarm_isHolRep_of_isTau
-- name    : GlobalTheory.JointHarm.isHolRep_of_isTau
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:07:14.861924+00:00
-- url     : https://prove2.me/theorems/d6b384ae-d420-56c5-8404-ebfe5c920218
-- title:
--   Joint Harm: is Hol Rep of is Tau
-- statement:
--   The Joint Harm construction uses the is Hol Rep of is Tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHolRepOfIsTau.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHolRepOfIsTau.lean#L40-L55

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Datum Matrix
open scoped InnerProductSpace Classical
open GlobalTheory GlobalTheory.JointHarm
variable {n : ℕ} {P : Type} [AddCommGroup P] [Module ℂ P]
variable {ι : Type}

theorem GlobalTheory.JointHarm.isHolRep_of_isTau {ε : Fin n → Bool} {abelian₂ : Fin n → ℝ} {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W} (h : GlobalTheory.Dec.IsTau ε abelian₂ τ w) :
    IsHolRep ε (innerₛₗ ℂ) (fun g => (τ g : W →ₗ[ℂ] W)) ∧
      IsBottom ε (fun g => (τ g : W →ₗ[ℂ] W)) (-abelian₂) w := by sorry
