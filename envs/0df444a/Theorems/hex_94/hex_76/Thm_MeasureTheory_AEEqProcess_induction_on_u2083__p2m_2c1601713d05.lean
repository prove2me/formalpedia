-- Prove2me | Theorems.hex_94.hex_76.Thm_MeasureTheory_AEEqProcess_induction_on_u2083__p2m_2c1601713d05
-- name    : MeasureTheory.AEEqProcess.induction_on_u2083__p2m_2c1601713d05
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:35:19.442862+00:00
-- url     : https://prove2.me/theorems/94765348-71cf-4d55-9f46-dfab65441735
-- title:
--   Measure Theory AEEq Process: induction on
-- statement:
--   The source theorem `MeasureTheory.AEEqProcess.induction_on₃` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/AEEq.lean#L172-L180

import Definitions.hex_d3.hex_69.Def_BrownianMotion_Auxiliary_AEEq_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Indistinguishable processes

We build a space of equivalence classes of processes, where two processes are treated as identical
if they are `Indistinguishable`. We form the set of equivalence classes under the relation of
being indistinguishable.
We consider equivalence classes of strongly adapted processes
(or, equivalently, of almost everywhere strongly adapted processes.)

## Notation

* `α →ₚ[μ, 𝓕] β`

## Main statements

* The linear structure of `L⁰` :
  Addition and scalar multiplication are defined on `L⁰` in the natural way, i.e.,
  `[f] + [g] := [f + g]`, `c • [f] := [c • f]`. So defined, `α →ₚ β` inherits the linear structure
  of `β`. For example, if `β` is a module, then `α →ₚ β` is a module over the same ring.

  See `mk_add_mk`, `neg_mk`, `mk_sub`, `smul_mk`,
  `coeFn_add`, `coeFn_neg`, `coeFn_sub`, `coeFn_smul`

* The order structure of `L⁰` :
  `≤` can be defined in a similar way: `[f] ≤ [g]` if `f a ≤ g a` for almost all `a` in domain.
  And `α →ₚ β` inherits the preorder and partial order of `β`.

  TODO: Define `sup` and `inf` on `L⁰` so that it forms a lattice. It seems that `β` must be a
  linear order, since otherwise `f ⊔ g` may not be a measurable function.

## Implementation notes

* `f.cast`:      To find a representative of `f : α →ₚ β`, use the coercion `(f : α → β)`, which
                 is implemented as `f.toFun`.
                 For each operation `op` in `L⁰`, there is a lemma called `coe_fn_op`,
                 characterizing, say, `(f op g : α → β)`.
* `AEEqProcess.mk`:  To construct an `L⁰` function `α →ₚ β` from an almost everywhere strongly
                 measurable function `f : α → β`, use `ae_eq_fun.mk`
* `comp`:        Use `comp g f` to get `[g ∘ f]` from `g : β → γ` and `[f] : α →ₚ γ` when `g` is
                 continuous. Use `compMeasurable` if `g` is only measurable (this requires the
                 target space to be second countable).
* `comp₂`:       Use `comp₂ g f₁ f₂` to get `[fun a ↦ g (f₁ a) (f₂ a)]`.
                 For example, `[f + g]` is `comp₂ (+)`

-/




open Topology Set Filter TopologicalSpace ENNReal EMetric MeasureTheory Function

variable {ι α β γ δ : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
  [Preorder ι] {𝓕 : Filtration ι mα}

open MeasureTheory

section MeasurableSpace

variable [TopologicalSpace β]
variable (𝓕 β)

variable (α)

variable {α β}

end MeasurableSpace

variable [TopologicalSpace δ]

open MeasureTheory.AEEqProcess


variable [TopologicalSpace β]

@[elab_as_elim]
theorem MeasureTheory.AEEqProcess.induction_on_u2083__p2m_2c1601713d05 {α' β' ι' : Type*} {mα' : MeasurableSpace α'} [TopologicalSpace β']
    {μ' : Measure α'} [Preorder ι'] {𝓕' : Filtration ι' mα'}
    {α'' β'' ι'' : Type*} {mα'' : MeasurableSpace α''} [TopologicalSpace β''] {μ'' : Measure α''}
    [Preorder ι''] {𝓕'' : Filtration ι'' mα''}
    (f : α →ₚ[μ, 𝓕] β) (f' : α' →ₚ[μ', 𝓕'] β') (f'' : α'' →ₚ[μ'', 𝓕''] β'')
    {p : (α →ₚ[μ, 𝓕] β) → (α' →ₚ[μ', 𝓕'] β') → (α'' →ₚ[μ'', 𝓕''] β'') → Prop}
    (H : ∀ f hf f' hf' f'' hf'', p (mk f hf) (mk f' hf') (mk f'' hf'')) : p f f' f'' := by sorry
