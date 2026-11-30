-- Prove2me | Theorems.hex_98.hex_38.Thm_ProbabilityTheory_Indistinguishable_fun_comp_u2082__p2m_74d3b7823b12
-- name    : ProbabilityTheory.Indistinguishable.fun_comp_u2082__p2m_74d3b7823b12
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:16:59.805408+00:00
-- url     : https://prove2.me/theorems/9838dd98-6c2b-5df1-a452-11ba341a589c
-- title:
--   Probability Theory Indistinguishable: fun comp
-- statement:
--   The source theorem `ProbabilityTheory.Indistinguishable.fun_comp₂` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Indistinguishable.lean#L70-L74

import Definitions.hex_b1.hex_25.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Indistinguishability of processes

In Mathlib, `E`-valued stochastic processes over a probability space `Ω` and indexed by a type `ι`
are represented as a family of `E`-valued random variables `X : ι → Ω → E` rather than as an
`ι → E`-valued random variable, following the convention on paper.

Two stochastic processes are said to be *indistinguishable* if they are almost everywhere equal
as `ι → E`-valued random variable, i.e. `(fun ω t ↦ X t ω) =ᵐ[P] (fun ω t ↦ Y t ω)`. This spelling
creates a lot of friction when manipulating indistinguishable processes, making it harder to use
for instance the `gcongr` tactic.

In this file we introduce a predicate `Indistinguishable P X Y`, denoted `X ≡ᵐ[P] Y`, which states
that `∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω`. The symbol `≡` can be typed with `\==`.

The recommended spelling for `Indistinguishable` in names is `indist`.

-/

public section

open MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y Z : ι → Ω → E}

open ProbabilityTheory.Indistinguishable

protected theorem ProbabilityTheory.Indistinguishable.fun_comp_u2082__p2m_74d3b7823b12 {F G : Type*} {Z T : ι → Ω → F} (h1 : X ≡ᵐ[P] Y)
    (h2 : Z ≡ᵐ[P] T) (f : E → F → G) :
    (fun t ω ↦ f (X t ω) (Z t ω)) ≡ᵐ[P] (fun t ω ↦ f (Y t ω) (T t ω)) := by sorry
