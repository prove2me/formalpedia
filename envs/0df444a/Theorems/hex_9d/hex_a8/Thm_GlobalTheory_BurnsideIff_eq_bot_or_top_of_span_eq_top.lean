-- Prove2me | Theorems.hex_9d.hex_a8.Thm_GlobalTheory_BurnsideIff_eq_bot_or_top_of_span_eq_top
-- name    : GlobalTheory.BurnsideIff.eq_bot_or_top_of_span_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:21.737634+00:00
-- url     : https://prove2.me/theorems/9da82372-d8dd-47c2-8788-98c4681e4674
-- title:
--   Burnside Iff: eq bot or top of span eq top
-- statement:
--   The Burnside Iff construction uses the eq bot or top of span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqBotOrTopOfSpanEqTop.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqBotOrTopOfSpanEqTop.lean#L9-L20

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantAll
import Definitions.hex_9e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqBotOrTopOfSpanEqTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
open GlobalTheory GlobalTheory.BurnsideIff

theorem GlobalTheory.BurnsideIff.eq_bot_or_top_of_span_eq_top {Γ k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (M : Γ → Matrix (Fin r) (Fin r) k) (h : Submodule.span k (Set.range M) = ⊤)
    (W : Submodule K (Fin r → K))
    (hW : ∀ g, ∀ x ∈ W, ((M g).map (algebraMap k K)).mulVec x ∈ W) : W = ⊥ ∨ W = ⊤ := by sorry
