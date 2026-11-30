-- Prove2me | Theorems.hex_ca.hex_3a.Thm_GlobalTheory_CompanionTheory_LevBd_comm_bd
-- name    : GlobalTheory.CompanionTheory.LevBd.comm_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:55.559199+00:00
-- url     : https://prove2.me/theorems/ca3a037d-b4b9-5701-acde-b79984e01c7d
-- title:
--   Lev Bd: comm bd
-- statement:
--   The Lev Bd construction uses the comm bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L163-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L163-L176

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
variable {A C : Bool → ι → ι → R} {Sx : ι → ι → Prop} [DecidableRel Sx] {r : Bool} {p q : ι}
variable {D : R}

theorem GlobalTheory.CompanionTheory.LevBd.comm_bd {Xl : Bool → ι → ι → R}
    (hA : ∀ s a b, D * A s a b - A s a b * D =
      (if b = q then A (xor r s) a p else 0) - (if a = p then A (xor r s) q b else 0))
    (hC : ∀ s a b, D * C s a b - C s a b * D =
      (if q = a then C (xor r s) p b else 0) - (if b = p then C (xor r s) a q else 0))
    (hX : ∀ s a b, D * Xl s a b - Xl s a b * D =
      (if q = a then Xl (xor r s) p b else 0) - (if b = p then Xl (xor r s) a q else 0)) :
    D * (∑ s, ∑ a, ∑ b, (Xl s a b + Wf A C s a b) * A s a b) =
      (∑ s, ∑ a, ∑ b, (Xl s a b + Wf A C s a b) * A s a b) * D := by sorry
