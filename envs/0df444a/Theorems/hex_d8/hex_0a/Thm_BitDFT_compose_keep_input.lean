-- Prove2me | Theorems.hex_d8.hex_0a.Thm_BitDFT_compose_keep_input
-- name    : BitDFT.compose_keep_input
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-18T06:09:43.420546+00:00
-- url     : https://prove2.me/theorems/d80a1733-9a18-5927-b5da-b060e1adbc94
-- title:
--   Composition of two machines where the second stage also reads the original input
-- statement:
--   Sequential composition of multitape machines in which the second stage also sees the original input.
--
--   Let $A$ and $S$ be multitape Turing machines in the shared model `IntMul.MultitapeTM` (read-only input tape, separate output tape, time = number of transitions). Then there are one machine $B$ and one constant $c>0$, depending only on $A$ and $S$, with the following property. For all binary words $x,y,z$ and all real bounds $t_1,t_2$:
--
--   1. if $A$, started on the input $x$ (with empty second argument), halts with output exactly $y$ within $t_1$ transitions, and
--   2. if $S$, started on the two-argument input $x\#y$, halts with output exactly $z$ within $t_2$ transitions,
--
--   then $B$, started on the input $x$, halts with output exactly $z$ within
--
--   $$
--   c\,\bigl(t_1+t_2+|x|+1\bigr)
--   $$
--
--   transitions.
--
--   This is the standard "run $A$, then run $S$ on the original input together with $A$'s output" composition. The output of $A$ has length at most $t_1$, so assembling the word $x\#y$ for the second stage costs $O(t_1+|x|)$ tape work; the bound charges all of it. The lemma lets any post-processing stage that needs the original headers (for instance the vector length and precision of a Fourier request) be attached to an arbitrary first-stage machine with only constant-factor overhead and no regularity assumption on running times.
--
--   **Formalization Note** The hypothesis on $A$ is `Computes A x y t₁` (output tape exactly `▷ y □ □ …` at halting). The hypothesis on $S$ is stated directly with `HaltsWithOutput x y t z`, i.e. $S$'s input tape holds `▷ x # y □ …`. The constructed $B$ must reproduce $z$ exactly on its own output tape, including the blank tail.
-- source:
--   Standard sequential composition of multitape Turing machines; machine model of A. Montanaro, Computational Complexity lecture notes (Cambridge 2012), Sections 3 and 3.4, as fixed in Definitions.Def_IntMul_MultitapeModel. Stated here as a reusable child for the reduction of BitDFT.rescale_output_machine.

import Definitions.hex_ec.hex_43.Def_BitDFT_Encoding
set_option autoImplicit false
open BitDFT

theorem BitDFT.compose_keep_input (A S : IntMul.MultitapeTM) :
    ∃ B : IntMul.MultitapeTM, ∃ c : ℝ, 0 < c ∧
      ∀ (x y z : List Bool) (t₁ t₂ : ℝ),
        Computes A x y t₁ →
        (∃ t : ℕ, (t : ℝ) ≤ t₂ ∧ S.HaltsWithOutput x y t z) →
        Computes B x z (c * (t₁ + t₂ + (x.length : ℝ) + 1)) := by sorry
