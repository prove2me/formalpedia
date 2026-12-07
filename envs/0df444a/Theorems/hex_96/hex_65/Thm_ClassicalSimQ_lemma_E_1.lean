-- Prove2me | Theorems.hex_96.hex_65.Thm_ClassicalSimQ_lemma_E_1
-- name    : ClassicalSimQ.lemma_E_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:03.972603+00:00
-- url     : https://prove2.me/theorems/9665ef74-bf2f-5f56-ae14-1e50f0ecfb90
-- title:
--   Lemma E.1 — moments of $\kappa=(|\langle x|h\rangle|^2+|\langle y|h\rangle|^2-1)_+$ over $\mathbb{CP}^d$
-- statement:
--   Let $d,n\ge1$ be integers and $x,y\in\mathbb{CP}^d$. For
--   $$
--   \kappa(h)=\big(|\langle x|h\rangle|^2+|\langle y|h\rangle|^2-1\big)_+,\qquad s=|\langle x|y\rangle|,
--   $$
--   where $r_+=\max\{r,0\}$, one has
--   $$
--   \int_{\mathbb{CP}^d}\kappa(h)^n\,dh=\frac{d!\,n!}{2\,(n+d)!}\cdot\frac{s^{\,n+d-1}}{(1+s)^{d-1}},
--   $$
--   with $dh$ the unitarily invariant probability measure on $\mathbb{CP}^d$.
--
--   For $d=2$ and $n=1,2$ this gives the Haar integrals behind Lemma D.2 and the qutrit protocol. For example, $d=n=1$ and $x=y$ give $1/4$.
--
--   Differences from the source:
--   - encoding: rays $x\in\mathbb{CP}^{d}$ with unit representatives, $|\langle x|h\rangle|^2$, Haar measure $dh$ → rank-one projectors `Ray (d+1)`, $\langle h|P_x|h\rangle$, and $h=W|0\rangle$ with $W$ Haar on $U(d+1)$; reason: $P_x$ determines the ray; $\langle h|P_x|h\rangle=|\langle x|h\rangle|^2$ for unit $h$; the law of $[W|0\rangle]$ is the invariant measure
--   - encoding: $s:=|\langle x|y\rangle|$ → `Real.sqrt (fid x y)` with `fid x y = tr(P_x P_y)`; $(\cdot)_+$ → `max (·) 0`; reason: $\operatorname{tr}(P_xP_y)=|\langle x|y\rangle|^2$, so the square root is the modulus; same values
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Lemma E.1, p. 61, Eq. (441)

import Mathlib
import Definitions.hex_b1.hex_b7.Def_ClassicalSimQ_FixedFidelity

namespace ClassicalSimQ

/-- **Lemma E.1** (de Gois, Santos and Vieira, arXiv:2609.04182v1, p. 61, Eq. (441)). Let
`d, n ≥ 1` and `x, y ∈ ℂP^d`. With `κ(h) = (|⟨x|h⟩|² + |⟨y|h⟩|² − 1)₊` and `s = |⟨x|y⟩|`,
`∫_{ℂP^d} κ(h)^n dh = d! n! / (2 (n + d)!) · s^{n+d−1} / (1 + s)^{d−1}`,
where `dh` is the unitarily invariant probability measure (`h = W|0⟩`, `W` Haar on `U(d+1)`). -/
theorem lemma_E_1 (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (x y : Ray (d + 1)) :
    haarVecInt d (fun h => (max (ovl x h + ovl y h - 1) 0) ^ n) =
      ((d.factorial : ℝ) * (n.factorial : ℝ) / (2 * ((n + d).factorial : ℝ))) *
        (Real.sqrt (fid x y) ^ (n + d - 1) / (1 + Real.sqrt (fid x y)) ^ (d - 1)) := by sorry

end ClassicalSimQ
