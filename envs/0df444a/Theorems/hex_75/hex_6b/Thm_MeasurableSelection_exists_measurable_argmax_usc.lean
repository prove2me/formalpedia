-- Prove2me | Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc
-- name    : MeasurableSelection.exists_measurable_argmax_usc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:28:50.303522+00:00
-- url     : https://prove2.me/theorems/756bb60e-48b9-48c2-ad5b-a7c5480d7793
-- title:
--   Measurable selection of maximizers of an upper semicontinuous function over a compact metrizable space
-- statement:
--   **Measurable selection of maximizers.**
--
--   Let $X$ be a topological space whose open sets are measurable, and let $Y$ be a nonempty compact metrizable space with its Borel $\sigma$-algebra. Let $g : X\times Y\to[-\infty,\infty]$ be upper semicontinuous on the product. Then there is a measurable map $f : X\to Y$ such that $f(x)$ is a maximum point of $g(x,\cdot)$ for every $x$:
--   $$
--   g\bigl(x,f(x)\bigr)=\sup_{y\in Y} g(x,y)\qquad (x\in X).
--   $$
--
--   This is the selection step used in the proof of Theorem 8.2.7 of Bäuerle–Rieder (case of an uncontrolled flow): a measurable $\tilde f$ with $w(t,x,\tilde f(t,x))=\sup_{u\in U}w(t,x,u)$ exists for the jointly upper semicontinuous function $w(t,x,u)=r(\varphi_t(x),u)+\lambda\int v\,dQ(\cdot\mid\varphi_t(x),u)$. The same lemma gives measurable relaxed maximizers in Theorem 8.2.6, applied to a compact metrizable space of probability measures.
--
--   **Formalization Note** The function takes values in `EReal`, so $-\infty$ is allowed. Measurability of $f$ refers to the Borel $\sigma$-algebra of $Y$; no countability assumption is made on $X$.
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), proof of Theorem 8.2.7, p.254 (selection of a maximizer f̃ of the usc function w); also Bäuerle & Rieder, Optimal control of piecewise deterministic Markov processes with finite time horizon (2010), proof of Theorem 3 a), https://publikationen.bibliothek.kit.edu/1000032908

import Mathlib

namespace MeasurableSelection

theorem exists_measurable_argmax_usc {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : X × Y → EReal) (hg : UpperSemicontinuous g) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, g (x, f x) = ⨆ y, g (x, y) := by sorry

end MeasurableSelection
