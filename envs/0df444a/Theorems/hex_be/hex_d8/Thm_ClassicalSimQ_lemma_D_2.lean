-- Prove2me | Theorems.hex_be.hex_d8.Thm_ClassicalSimQ_lemma_D_2
-- name    : ClassicalSimQ.lemma_D_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:03.764663+00:00
-- url     : https://prove2.me/theorems/bed863a7-ee81-587a-b5c8-2fc50e23c1c6
-- title:
--   Lemma D.2 — the threshold integrals over $\mathbb{CP}^2$ equal $|\langle x|y\rangle|^2/18$
-- statement:
--   Let $R=\{(\alpha,\beta)\in[0,1]^2:\ \alpha\ge\beta,\ \alpha+\beta\ge1\}$. For every $x,y\in\mathbb{CP}^2$,
--   $$
--   \frac23\int_{\mathbb{CP}^2}\int_{1/2}^{1}\mathbf 1\{|\langle x|h\rangle|^2>\alpha\}\,\mathbf 1\{|\langle y|h\rangle|^2>1-\alpha\}\,d\alpha\,dh
--   +\frac83\int_{\mathbb{CP}^2}\int_{R}\mathbf 1\{|\langle x|h\rangle|^2>\alpha\}\,\mathbf 1\{|\langle y|h\rangle|^2>\beta\}\,d\alpha\,d\beta\,dh=\frac{|\langle x|y\rangle|^2}{18},
--   $$
--   where $dh$ is the normalised Haar (unitarily invariant) probability measure on $\mathbb{CP}^2$ and $d\alpha$, $d\alpha\,d\beta$ are Lebesgue measures.
--
--   The left side is the probability that both local threshold tests of the postselected qutrit construction succeed; with $y=x$ it shows that Alice's test succeeds with probability $1/18$, independently of $x$.
--
--   Differences from the source:
--   - encoding: rays $x\in\mathbb{CP}^{d}$ with unit representatives, $|\langle x|h\rangle|^2$, Haar measure $dh$ → rank-one projectors `Ray (d+1)`, $\langle h|P_x|h\rangle$, and $h=W|0\rangle$ with $W$ Haar on $U(d+1)$; reason: $P_x$ determines the ray; $\langle h|P_x|h\rangle=|\langle x|h\rangle|^2$ for unit $h$; the law of $[W|0\rangle]$ is the invariant measure
--   - encoding: $\int_{1/2}^{1}\dots d\alpha$ and $\int_R\dots d\alpha\,d\beta$ → set integrals over $[1/2,1]$ and over $R\subseteq\mathbb R^2$ for Lebesgue measure; reason: same integrals
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Lemma D.2, p. 43, Eqs. (301), (309)

import Mathlib
import Definitions.hex_b1.hex_b7.Def_ClassicalSimQ_FixedFidelity

open MeasureTheory

namespace ClassicalSimQ

/-- **Lemma D.2** (de Gois, Santos and Vieira, arXiv:2609.04182v1, p. 43, Eq. (309)). For every
`x, y ∈ ℂP²`,
`(2/3) ∫_{ℂP²} ∫_{1/2}^{1} 1{|⟨x|h⟩|² > α} 1{|⟨y|h⟩|² > 1−α} dα dh
 + (8/3) ∫_{ℂP²} ∫_R 1{|⟨x|h⟩|² > α} 1{|⟨y|h⟩|² > β} dα dβ dh = |⟨x|y⟩|² / 18`,
with `R = {(α, β) ∈ [0,1]² : α ≥ β, α + β ≥ 1}` (Eq. (301)), `dh` the unitarily invariant
probability measure on `ℂP²` and Lebesgue measure in `α` and `(α, β)`. -/
theorem lemma_D_2 (x y : Ray 3) :
    (2 / 3 : ℝ) * haarVecInt 2 (fun h => ∫ α in Set.Icc (1 / 2 : ℝ) 1,
        (if ovl x h > α ∧ ovl y h > 1 - α then (1 : ℝ) else 0)) +
    (8 / 3 : ℝ) * haarVecInt 2 (fun h =>
        ∫ p in {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.2 ≤ p.1 ∧ 1 ≤ p.1 + p.2},
          (if ovl x h > p.1 ∧ ovl y h > p.2 then (1 : ℝ) else 0)) =
    fid x y / 18 := by sorry

end ClassicalSimQ
