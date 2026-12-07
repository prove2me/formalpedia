-- Prove2me | Theorems.hex_94.hex_85.Thm_SepMeasures_theorem_1_3
-- name    : SepMeasures.theorem_1_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-11-10T09:12:24.444408+00:00
-- url     : https://prove2.me/theorems/94857d9d-10d1-4042-80d8-aa4b819d70b1
-- title:
--   Theorem 1.3 — for every $d\ge1$ and every norm on $\mathbb R^d$, $\alpha(\mathcal P^d)\ge 1/3$
-- statement:
--   Throughout, $\|\cdot\|$ is an arbitrary norm on $\mathbb R^d$. For probability measures $\mu,\nu$ on $\mathbb R^d$ with finite first moments, $L_{\mu,\nu}=\int\!\!\int\|x-y\|\,d\mu(x)\,d\nu(y)$ is the expected red–blue distance and, for an oriented affine hyperplane $H=\{u\cdot x=c\}$ ($u\neq0$) with open half-spaces $H^\pm$, $C_{\mu,\nu}(H)$ is the same integral restricted to the pairs strictly separated by $H$, $\mathrm{Sep}(H)=(H^+\times H^-)\cup(H^-\times H^+)$. The **cut ratio** of a family $\mathcal F$ is
--   $$\alpha(\mathcal F)=\inf_{(\mu,\nu)\in\mathcal F,\ L_{\mu,\nu}>0}\ \sup_{H}\ \frac{C_{\mu,\nu}(H)}{L_{\mu,\nu}}.$$
--   $\mathcal P^d$ is the family of pairs $(\mu,\nu)$ of probability measures with finite first moments whose atom sets are disjoint with union in affine general position (every at most $d+1$ of the points are affinely independent) and whose non-atomic parts give measure $0$ to every affine hyperplane. For every $d\ge1$ and every norm on $\mathbb R^d$,
--   $$\alpha(\mathcal P^d)\ \ge\ \frac13 .$$
--   That is, for every pair $(\mu,\nu)\in\mathcal P^d$ and every $\varepsilon>0$ some affine hyperplane strictly separates red–blue pairs carrying at least a $(1/3-\varepsilon)$ fraction of the expected red–blue distance.
--
--   This is the paper's headline result: the one-dimensional guarantee of $1/3$ persists in every dimension and for every norm, under the general-position conditions defining $\mathcal P^d$.
--
--   **Formalization Note** The norm is a definite seminorm $N$ on `EuclideanSpace ℝ (Fin d)`; hyperplanes are oriented pairs $(u\neq0,c)$; the cut ratio is a real infimum over the pairs with $L>0$ of a real supremum over hyperplanes, both honest because $0\le C(H)\le L$ and the family contains pairs with $L>0$.
--
--   Differences from the source:
--   - encoding: a norm ‖·‖ on ℝ^d → N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) with N x = 0 → x = 0; reason: a definite seminorm is exactly a norm; the Euclidean structure of EuclideanSpace is used only for hyperplane equations, Lebesgue measure, balls and dist(x, H), as in the paper
--   - encoding: µ_na := µ − Σ_{x∈Atom(µ)} µ({x})δ_x → µ.restrict (atoms µ)ᶜ with atoms µ = {x | µ {x} ≠ 0}; reason: for a finite measure the atom set is countable, so the two measures are equal
--   - encoding: finite first moment ∫‖x‖ dµ(x) < ∞ → ∫⁻ x, ENNReal.ofReal (N x) ∂µ < ⊤; reason: the same condition, written as a lower Lebesgue integral
--   - encoding: L_{µ,ν} and C_{µ,ν}(H) as double integrals of ‖x − y‖ → Bochner integrals of N (x − y) over µ.prod ν (restricted to Sep H for C); reason: for pairs with finite first moments the integrand is integrable, so the values are the paper's
--   - encoding: α(F) = inf over (µ,ν) ∈ F with L > 0 of sup over H ∈ ℍ^d of C(H)/L → cutRatio: ⨅ in ℝ over the pairs of F with 0 < totalDist, of ⨆ in ℝ over oriented hyperplanes Hyp d = (u ≠ 0, c); reason: the index set is non-empty for these families when d ≥ 1 and every C(H)/L lies in [0, 1], so the real ⨅ and ⨆ are the paper's inf and sup; the two orientations of a hyperplane give the same Sep(H)
-- source:
--   Correa–Griesbach–Harb–Hommelsheim–Jlibene–Livanos–Solan, Separating Measures by Hyperplanes (manuscript, STOC 2027 submission, sha256 96a8692407ff1815980863f3baa9c5d7b90ba27e781ed19063306f67d26fa82f), Theorem 1.3, p.5 (proved by Theorems 3.1, 3.2, 3.3, pp.15–25, with Lemmas 6.1 and 6.2, pp.45–52)

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families

open MeasureTheory

namespace SepMeasures

/-- Correa–Griesbach–Harb–Hommelsheim–Jlibene–Livanos–Solan, *Separating Measures by Hyperplanes*
(manuscript, sha256 96a86924…fa82f), Theorem 1.3, p.5: for every `d ≥ 1` and every
norm on `ℝ^d`, `α(𝒫^d) ≥ 1/3`.

**Formalization Note.** The norm is a `Seminorm` `N` on `EuclideanSpace ℝ (Fin d)` with
`N x = 0 → x = 0`; it measures `L`, `C(H)` and the first moments. Hyperplanes are oriented
`(u ≠ 0, c)` with open half-spaces (strict separation). `cutRatio` is the infimum, over pairs
of `𝒫^d` with `L > 0`, of the supremum over hyperplanes of `C(H)/L`, in `ℝ`. `𝒫^d`
contains pairs with `L > 0` for `d ≥ 1`, so the infimum is over a non-empty set. -/
theorem theorem_1_3 (d : ℕ) (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    (1 / 3 : ℝ) ≤ cutRatio N (P d N) := by sorry

end SepMeasures
