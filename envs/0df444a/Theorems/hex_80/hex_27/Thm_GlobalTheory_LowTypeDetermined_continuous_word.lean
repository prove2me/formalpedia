-- Prove2me | Theorems.hex_80.hex_27.Thm_GlobalTheory_LowTypeDetermined_continuous_word
-- name    : GlobalTheory.LowTypeDetermined.continuous_word
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:24:58.669178+00:00
-- url     : https://prove2.me/theorems/8027df43-cb55-5475-a5ce-02baeba20ac6
-- title:
--   Low Type Determined: continuous word
-- statement:
--   The Low Type Determined construction uses the continuous word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicitySpaceEqZeroOfLowestKTypes.lean#L269-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicitySpaceEqZeroOfLowestKTypes.lean#L269-L294

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.LowTypeDetermined.continuous_word (hG : IsUnit G) (hρ : IsURepOn (Formalism.QuantumDeterminants.UH G) ρ) (hd : Dense (smoothAll G ρ : Set H))
    {T α : Type} [TopologicalSpace T] (Y : α → T → Matrix (Fin n) (Fin n) ℂ) (l : List α)
    (hY : ∀ a ∈ l, Continuous (Y a) ∧ ∀ t, Y a t ∈ lie G) {w : H} (hw : w ∈ smooth G ρ) :
    ∃ v : T → smooth G ρ, (∀ t, (v t : H) = l.foldr (fun a => dRep ρ (Y a t)) w) ∧
      ∀ f : smooth G ρ →ₗ[ℂ] H, Continuous fun t => f (v t) := by sorry
