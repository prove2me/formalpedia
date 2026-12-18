-- Prove2me | Theorems.hex_be.hex_1e.Thm_KDistinctLB_lemma_6_8
-- name    : KDistinctLB.lemma_6_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:27.929534+00:00
-- url     : https://prove2.me/theorems/be1e0927-8eb1-51bc-a8d8-1f72a59947e1
-- title:
--   Lemma 6.8 — highlighted singleton: $\|\Upsilon^+_\bullet\phi\|\le O(\sqrt{t/n})\|\Upsilon_\circ\phi\|$ on $\mathcal X_{\le t}$
-- statement:
--   Let $\mu_\circ$ be a partition of $[n]$ with $s$ singletons and $\mu_\bullet$ the same partition with one singleton $\{a\}$ highlighted; let $M_\circ$, $M_\bullet$ be their orbits (uniformly distributed, relaxed setting). Then for every $\phi\in\mathcal X_{\le t}$,
--   $$s\,\|\Upsilon^+_\bullet\phi\|^2\le t\,\|\Upsilon_\circ\phi\|^2,$$
--   so $\|\Upsilon^+_\bullet\phi\|\le\sqrt{t/s}\,\|\Upsilon_\circ\phi\|=O(\sqrt{t/n})\,\|\Upsilon_\circ\phi\|$ when $\mu_\circ$ has $s=\Omega(n)$ singletons.
--
--   Differences from the source:
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - generalization: μ_∘ has Ω(n) singletons; conclusion ‖Υ⁺_•ϕ‖ ≤ O(√(t/n))‖Υ_∘ϕ‖ → any number s of singletons; conclusion s‖Υ⁺_•ϕ‖² ≤ t‖Υ_∘ϕ‖²; reason: this is the bound the proof establishes (p. 38); with s ≥ cn it gives the printed bound with constant 1/√c
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 37, Lemma 6.8

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

namespace KDistinctLB

/-- **Lemma 6.8** (arXiv:2604.05133v2, p. 37), with the explicit constant of its proof (p. 38).
Let `M_∘` be the orbit of a partition `μ_∘` with `s` singletons and `M_•` the orbit of `μ_∘` with
one singleton `{a}` highlighted (uniform distributions). Then for every `ϕ ∈ X_{≤t}`:
`s ‖Υ⁺_•ϕ‖² ≤ t ‖Υ_∘ϕ‖²`, i.e. `‖Υ⁺_•ϕ‖ ≤ √(t/s) ‖Υ_∘ϕ‖ = O(√(t/n)) ‖Υ_∘ϕ‖` when `s = Ω(n)`. -/
theorem lemma_6_8 {n q : ℕ} [NeZero q] (μo : Setoid (Fin n)) (a : Fin n)
    (ha : blockSet μo (blk μo a) = {a}) (t : ℕ) (φ : EuclideanSpace ℂ (Inp n q))
    (hφ : φ ∈ Xle n q t) :
    (numBlocksOfSize μo 1 : ℝ) *
        ‖app ((hlUniform (q := q) (horbit (μo, {a}))).knowOp (hlKS (horbit (μo, {a})))) φ‖ ^ 2 ≤
      t * ‖app (plainUniform (q := q) (orbit μo)).Ups φ‖ ^ 2 := by sorry

end KDistinctLB
