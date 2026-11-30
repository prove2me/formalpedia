-- Prove2me | Theorems.hex_bc.hex_bd.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_parabolicInd_of_factors
-- name    : GroundTheory.Automorphic.Parabolic.hasFiniteLength_parabolicInd_of_factors
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:54.110487+00:00
-- url     : https://prove2.me/theorems/bcbda16e-f03b-57ec-ac69-ec9160cd0294
-- title:
--   Parabolic: has Finite Length parabolic Ind of factors
-- statement:
--   The Parabolic construction uses the has Finite Length parabolic Ind of factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L189-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L189-L222

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
open GroundTheory.Automorphic.Parabolic
open Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ} {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup W''] [Module ℂ W''] {σ : Representation ℂ (levi F n β) W}
  {σ' : Representation ℂ (levi F n β) W'} {σ'' : Representation ℂ (levi F n β) W''}

theorem GroundTheory.Automorphic.Parabolic.hasFiniteLength_parabolicInd_of_factors {W₀ : Type u} [AddCommGroup W₀] [Module ℂ W₀]
    {σ₀ : Representation ℂ (levi F n β) W₀} (hσ : IsSmooth σ₀) (hfl : HasFiniteLength σ₀)
    (H : ∀ (W' : Type u) [AddCommGroup W'] [Module ℂ W'] (ρ : Representation ℂ (levi F n β) W')
      [ρ.IsIrreducible], IsSmooth ρ → IsSubquotient ρ σ₀ → HasFiniteLength (parabolicInd F n β ρ)) :
    HasFiniteLength (parabolicInd F n β σ₀) := by sorry
