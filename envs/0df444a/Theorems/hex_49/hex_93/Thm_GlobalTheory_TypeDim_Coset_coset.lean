-- Prove2me | Theorems.hex_49.hex_93.Thm_GlobalTheory_TypeDim_Coset_coset
-- name    : GlobalTheory.TypeDim.Coset.coset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:10:29.147204+00:00
-- url     : https://prove2.me/theorems/499345f9-6542-5cd4-98e2-34eb9e187990
-- title:
--   Coset: coset
-- statement:
--   The Coset construction uses the coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L212-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L212-L271

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
import Definitions.hex_28.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriMemParab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.Coset
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TypeDim.Coset.coset : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (g : GL (Fin (r + t)) k), ∃ (p : parab k (part r t)) (w : Equiv.Perm (Fin (r + t))) (S : Finset (Fin r)) (a a₁ : GL (Fin r) 𝒪[k]) (h : GL (Fin (r + t)) 𝒪[k]) (d : GL (Fin t) 𝒪[k]), Nice r t w S ∧ red k r a₁ = 1 ∧ HasBlocks h a₁ d ∧ g = p * (GlobalTheory.Parabolic.permGL k w * diagOne k r t a * incl k (r + t) h) := by sorry
