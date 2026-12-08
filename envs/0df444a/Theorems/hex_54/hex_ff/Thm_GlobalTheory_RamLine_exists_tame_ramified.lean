-- Prove2me | Theorems.hex_54.hex_ff.Thm_GlobalTheory_RamLine_exists_tame_ramified
-- name    : GlobalTheory.RamLine.exists_tame_ramified
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:00:21.103774+00:00
-- url     : https://prove2.me/theorems/54ff6303-93ec-59f7-8d4d-d5c3d42bed4d
-- title:
--   Ram Line: exists tame ramified
-- statement:
--   The Ram Line construction uses the exists tame ramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTameRamified.lean#L306-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTameRamified.lean#L306-L349

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RamLine
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (p : SplitPt D k)
variable {p} {N : ℕ}

theorem GlobalTheory.RamLine.exists_tame_ramified : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k) (S : HSp D), S.rank = 1 → ∀ β : Frame p S (Fin 1), 2 < Nat.card (IsLocalRing.ResidueField 𝒪[k]) → ∃ f : GA D S → ℂ, IsContAut S f ∧ (∀ g : GL (Fin 1) k, valuation k (g.val 0 0 - 1) < 1 → β.rep g f = f) ∧ ∃ g : GL (Fin 1) k, valuation k (g.val 0 0) = 1 ∧ β.rep g f ≠ f := by sorry
