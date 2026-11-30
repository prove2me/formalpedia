-- Prove2me | Theorems.hex_c0.hex_73.Thm_GlobalTheory_LowestKTypeDetermines_uEquiv_trans
-- name    : GlobalTheory.LowestKTypeDetermines.uEquiv_trans
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:10.803643+00:00
-- url     : https://prove2.me/theorems/c0739c9b-8e47-5b83-bc0d-6eec91fe34d9
-- title:
--   Lowest KType Determines: u Equiv trans
-- statement:
--   The Lowest KType Determines construction uses the u Equiv trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L30-L34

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

theorem GlobalTheory.LowestKTypeDetermines.uEquiv_trans {H'' : Type} [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']
    {υ : Matrix (Fin n) (Fin n) ℂ → (H'' →L[ℂ] H'')} (h : UEquiv ε σ τ) (h' : UEquiv ε τ υ) : UEquiv ε σ υ := by sorry
