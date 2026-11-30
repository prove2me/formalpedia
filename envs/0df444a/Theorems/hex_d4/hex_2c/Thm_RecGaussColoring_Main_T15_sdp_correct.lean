-- Prove2me | Theorems.hex_d4.hex_2c.Thm_RecGaussColoring_Main_T15_sdp_correct
-- name    : RecGaussColoring.Main.T15.sdp_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:08:19.956126+00:00
-- url     : https://prove2.me/theorems/d42ca6ff-5280-561d-97a5-c0769cfa44dd
-- title:
--   The explicit ellipsoid vector-coloring step succeeds on 3-colorable graphs
-- statement:
--   Let $G$ be a $3$-colorable graph on $n \ge 3$ vertices. Let $W = \mathtt{sdpOut}$ be the output of the explicit feasibility ellipsoid method of `RecGaussColoring_T15_Alg` on the encoding of $G$. Then $W$ is a symmetric rational matrix with
--   1. $x^{\mathsf T} W x \ge 0$ for all rational $x$ (positive semidefinite),
--   2. $W_{ii} = 1$ for every $i$,
--   3. $|W_{ij} + \tfrac12| \le 1/n^2$ for every edge $ij$.
--
--   The point is that the ellipsoid method finds a feasible center within its iteration budget. If $\chi$ is a $3$-coloring, the matrix $Y^*$ with $Y^*_{ij} = 1$ when $\chi(i)=\chi(j)$ and $-\tfrac12$ otherwise is positive semidefinite. So the set $\{ y : G(y) + \eta I \succeq 0 \}$ contains the ball of radius $\eta/2$ around the off-diagonal coordinates of $Y^*$, and the volume argument rules out $T$ consecutive infeasible centers.
--
--   **Formalization Note.** Properties 2 and 3 hold by construction. Property 1 needs the ellipsoid analysis (compare `cut_step`, `psdWitness_none/some` and `prec_ok` in the accepted STOC2027BoolCSP ellipsoid-solver proof, submission 204d9d73).
-- source:
--   Narang–Tang, Improved SDP Coloring of 3-Colorable Graphs (STOC 2027 submission #295), Theorem 1.5 (p. 5) and its proof in §3.2 (p. 21); Gaussian sampler: STOC2027BoolCSP Lemma 7.3. Vector-coloring SDP step (ellipsoid method of STOC2027BoolCSP §7.1, specialised).

import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15

/-- The ellipsoid vector-coloring step succeeds on every 3-colorable graph with `n ≥ 3`: its output
is a symmetric positive semidefinite rational matrix with unit diagonal whose edge entries are
within `1/n²` of `-1/2`. -/
theorem sdp_correct (I : Graph3) (hn : 3 ≤ I.n) (h3 : ThreeColorable I) :
    (sdpOut I.n (adjOf (encGraph I) I.n))ᵀ = sdpOut I.n (adjOf (encGraph I) I.n) ∧
    (∀ x : Fin I.n → ℚ, 0 ≤ x ⬝ᵥ sdpOut I.n (adjOf (encGraph I) I.n) *ᵥ x) ∧
    (∀ i, sdpOut I.n (adjOf (encGraph I) I.n) i i = 1) ∧
    ∀ i j, I.G.Adj i j →
      |((sdpOut I.n (adjOf (encGraph I) I.n) i j : ℚ) : ℝ) + 1/2| ≤ 1 / (I.n : ℝ)^2 := by sorry

end RecGaussColoring.Main.T15
