-- Prove2me | Theorems.hex_b2.hex_f9.Thm_GlobalTheory_LowestKTypeDetermines_param_eq
-- name    : GlobalTheory.LowestKTypeDetermines.param_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:48:22.098457+00:00
-- url     : https://prove2.me/theorems/b2f90852-3f40-44c7-9c4b-01db29ae9dcb
-- title:
--   Lowest KType Determines: param eq
-- statement:
--   The Lowest KType Determines construction uses the param eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L221-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L221-L252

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

theorem GlobalTheory.LowestKTypeDetermines.param_eq {lam mu : Fin n → ℝ} (hl : IsHCParam lam) (hm : IsHCParam mu) (hσ : IsDS ε lam σ)
    (s : Equiv.Perm (Fin n)) (hs : ∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) (hτ : IsHCDS (ε ∘ s) mu τ)
    (he : UEquiv (ε ∘ s) (fun g => σ (g.submatrix s.symm s.symm)) τ) : s = 1 ∧ mu = lam := by sorry
