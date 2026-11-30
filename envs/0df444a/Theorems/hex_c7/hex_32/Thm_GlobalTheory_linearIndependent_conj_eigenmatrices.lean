-- Prove2me | Theorems.hex_c7.hex_32.Thm_GlobalTheory_linearIndependent_conj_eigenmatrices
-- name    : GlobalTheory.linearIndependent_conj_eigenmatrices
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:01.134277+00:00
-- url     : https://prove2.me/theorems/c73220e1-c947-41c8-9093-50ef5e923f1b
-- title:
--   Global Theory: linear Independent conj eigenmatrices
-- statement:
--   The Global Theory construction uses the linear Independent conj eigenmatrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteQuadraticCharactersInAdjoint.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteQuadraticCharactersInAdjoint.lean#L7-L37

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_49.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuadraticCharactersInAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.linearIndependent_conj_eigenmatrices {Γ k ι : Type} [Group Γ] [Field k] {n : ℕ}
    (r : Γ →* GL (Fin n) k) (ψ : ι → Γ →* k) (hψ : Function.Injective ψ)
    (X : ι → Matrix (Fin n) (Fin n) k) (hX : ∀ i, X i ≠ 0)
    (h : ∀ i g, ((r g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X i =
      ψ i g • (X i * ((r g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))) :
    LinearIndependent k X := by sorry
