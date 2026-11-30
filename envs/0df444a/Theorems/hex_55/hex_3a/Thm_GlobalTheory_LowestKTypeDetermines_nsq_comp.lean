-- Prove2me | Theorems.hex_55.hex_3a.Thm_GlobalTheory_LowestKTypeDetermines_nsq_comp
-- name    : GlobalTheory.LowestKTypeDetermines.nsq_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:25:28.629357+00:00
-- url     : https://prove2.me/theorems/553ac892-d27e-4786-92b8-644220d30033
-- title:
--   Lowest KType Determines: nsq comp
-- statement:
--   The Lowest KType Determines construction uses the nsq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L209-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L209-L210

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}

theorem GlobalTheory.LowestKTypeDetermines.nsq_comp (s : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : nsq (x ∘ s) = nsq x := by sorry
