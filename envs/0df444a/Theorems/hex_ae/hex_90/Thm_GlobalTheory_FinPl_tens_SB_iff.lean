-- Prove2me | Theorems.hex_ae.hex_90.Thm_GlobalTheory_FinPl_tens_SB_iff
-- name    : GlobalTheory.FinPl.tens_SB_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:43:53.047926+00:00
-- url     : https://prove2.me/theorems/ae901ad2-dc61-51c1-8360-bb9eeab0d8e0
-- title:
--   Fin Pl: tens SB iff
-- statement:
--   The Fin Pl construction uses the tens SB iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OfTensColMem.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OfTensColMem.lean#L66-L73

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_1d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OfTensColMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl

theorem GlobalTheory.FinPl.tens_SB_iff : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'],
    (∀ (Ψ : Matrix n n' k → ℂ) (a : (n → k) → ℂ), Ψ ∈ SB (Matrix n n' k) → a ∈ SB (n → k) → tensCol Ψ a ∈ SB (Matrix n (n' ⊕ Fin 1) k)) ∧
    (∀ (Ψ : Matrix n n' k → ℂ) (a : (n → k) → ℂ), tensCol Ψ a ∈ SB (Matrix n (n' ⊕ Fin 1) k) → a ≠ 0 → Ψ ∈ SB (Matrix n n' k)) ∧
    (∀ (Ψ : Matrix n' n k → ℂ) (b : (n → k) → ℂ), Ψ ∈ SB (Matrix n' n k) → b ∈ SB (n → k) → tensRow Ψ b ∈ SB (Matrix (n' ⊕ Fin 1) n k)) ∧
    (∀ (Ψ : Matrix n' n k → ℂ) (b : (n → k) → ℂ), tensRow Ψ b ∈ SB (Matrix (n' ⊕ Fin 1) n k) → b ≠ 0 → Ψ ∈ SB (Matrix n' n k)) := by sorry
