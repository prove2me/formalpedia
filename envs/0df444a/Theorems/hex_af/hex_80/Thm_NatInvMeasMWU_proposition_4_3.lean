-- Prove2me | Theorems.hex_af.hex_80.Thm_NatInvMeasMWU_proposition_4_3
-- name    : NatInvMeasMWU.proposition_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:51.778117+00:00
-- url     : https://prove2.me/theorems/af80f107-d387-5c7d-927b-27174785fb79
-- title:
--   Proposition 4.3 — time averages along an a.e.-attracting periodic orbit converge to the orbit average
-- statement:
--   Let $X$ be a compact metric space, $f:X\to X$ and $O:X\to\mathbb R$ continuous, and $\nu$ any measure on $X$. Suppose $z$ lies on an attracting periodic orbit of period $n>0$ that attracts $\nu$-almost every initial state. Then for $\nu$-almost every $x$ there is $L$ such that the time average $\hat O(f^j(z))$ exists and equals $L$ for every orbit point $f^j(z)$, $j<n$, the time averages $\hat O(f^i(x))$ exist for all $i$, and $\lim_{i\to\infty}\hat O(f^i(x))=L$.
--
--   Differences from the source:
--   - generalization: "almost all", with respect to a reference measure the proposition does not name (footnote 2), on the Borel σ-algebra → every measure ν on X, for an arbitrary σ-algebra on X, in both the hypothesis and the conclusion; reason: the conclusion holds at every attracted point, so the exceptional set is contained in the ν-null set of non-attracted points; Borel measures, including Lebesgue measure, are instances
--   - reading: lim_{i→∞} Ô(f^i(x)) = Ô(z), with Ô defined "when the appropriate limit exists" → existence of Ô(f^i x) for all i, of Ô(f^j z) for every orbit point with one common value L, and convergence to L; reason: the source asserts these limits; stating existence avoids a junk limit value
--   - reading: the trajectory of x is attracted to the orbit of z → f^k(x) eventually lies in every neighbourhood of the orbit (Tendsto to 𝓝ˢ of the orbit); reason: for the finite orbit in a metric space this is dist(f^k x, orbit) → 0
-- source:
--   arXiv:2607.21805v1, Proposition 4.3, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace NatInvMeasMWU

/-- **Proposition 4.3** (arXiv:2607.21805v1, p. 7 (PDF 8)). Let `X` be a compact metric space,
`f : X → X` and `O : X → ℝ` continuous (Assumption 1), and `ν` any measure on `X` (the measure
with respect to which "almost all" is meant). Suppose `z` lies on an attracting periodic orbit of
period `n > 0` that attracts `ν`-almost every initial state. Then for `ν`-almost every `x` there is
a value `L` such that the time average `Ô(z') = L` exists for every point `z' = f^j(z)` of the
orbit (so `L = Ô(z)` for an arbitrary orbit point `z`), the time averages `Ô(f^i(x))` exist for
every `i`, and `lim_{i→∞} Ô(f^i(x)) = L`. -/
theorem proposition_4_3 {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (ν : Measure X) (f : X → X) (hf : Continuous f) (O : X → ℝ) (hO : Continuous O)
    (n : ℕ) (z : X) (hz : IsAttractingPeriodicPt f n z)
    (hattr : ∀ᵐ x ∂ν, AttractedTo f n z x) :
    ∀ᵐ x ∂ν, ∃ L : ℝ, (∀ j < n, HasTimeAvg f O (f^[j] z) L) ∧
      ∃ g : ℕ → ℝ, (∀ i, HasTimeAvg f O (f^[i] x) (g i)) ∧ Tendsto g atTop (𝓝 L) := by sorry

end NatInvMeasMWU
