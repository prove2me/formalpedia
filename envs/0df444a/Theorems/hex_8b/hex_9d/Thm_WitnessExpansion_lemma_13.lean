-- Prove2me | Theorems.hex_8b.hex_9d.Thm_WitnessExpansion_lemma_13
-- name    : WitnessExpansion.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:52.480081+00:00
-- url     : https://prove2.me/theorems/8b9dbbb9-6546-531c-932a-9b2eff4fa8b9
-- title:
--   Lemma 13 — $\beta_{n,p}>0$
-- statement:
--   For $1\le p\le\lfloor n/4\rfloor$, $\beta_{n,p}=\sum_{j=1}^p(-1)^j\frac{2p}{p+j}\binom{p+j}{p-j}\frac{e_{n,j}}{4^{n-3j}}>0$ (F134), where $e_{n,j}=[z^{\lfloor n/2\rfloor-j}](1+z)^{n-4j}(1-z)^{2j}$ (F133).
--
--   Differences from the source:
--   - encoding: β_{n,p} a real number → beta n p : ℚ (exact rational arithmetic); reason: every term is rational; the natural subtractions n − 4j, n − 3j, ⌊n/2⌋ − j, p − j are exact since 1 ≤ j ≤ p ≤ ⌊n/4⌋
-- source:
--   arXiv:2606.27105v1, Lemma 13, p. 69

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 13** (`β_{n,p}` is strictly positive), arXiv:2606.27105v1, p. 69. For
`1 ≤ p ≤ ⌊n/4⌋`, `β_{n,p} = Σ_{j=1}^p (−1)^j (2p/(p+j)) C(p+j, p−j) e_{n,j}/4^{n−3j} > 0` (F134),
with `e_{n,j} = [z^{⌊n/2⌋−j}](1+z)^{n−4j}(1−z)^{2j}` (F133). -/
theorem lemma_13 (n p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n / 4) : 0 < beta n p := by sorry

end WitnessExpansion
