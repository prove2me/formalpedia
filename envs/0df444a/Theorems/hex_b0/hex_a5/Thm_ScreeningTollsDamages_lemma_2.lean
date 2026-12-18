-- Prove2me | Theorems.hex_b0.hex_a5.Thm_ScreeningTollsDamages_lemma_2
-- name    : ScreeningTollsDamages.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:31.440886+00:00
-- url     : https://prove2.me/theorems/b0a5a7e1-af89-562d-af8f-e33826a9a91a
-- title:
--   Lemma 2 — total welfare equals $U_A(1) - \int_0^1 U_A'(a)F(a,\hat z(a))\,da$ (12)
-- statement:
--   Let $F$ be a nonatomic type distribution on $[0,1]^2$ and consider a mechanism satisfying (IC) and (IR) with boundary $z : [\underline a, \bar a] \to [\underline b, 1]$ (Section 6's normalization $\bar b = 1$) and A-indirect utility $U_A$. Then total welfare $\int u_{a,b}(a,b)\,dF(a,b)$ equals $U_A(1) - \int_0^1 U_A'(a) F(a, \hat z(a))\,da$ (12).
--
--   Differences from the source:
--   - generalization: a (feasible) mechanism under F with full support on [0,1]² (Section 5, p. 10) → any well-formed mechanism satisfying (IC) and (IR) on [0,1]² under any nonatomic F; the supply constraints and full support are not assumed; reason: the argument (Appendix C) uses only (IC) and (IR) and the claim is pointwise in the types (Lemma 2: the layer-cake computation holds for every probability measure on [0,1]²); every feasible mechanism under a full-support F is such a mechanism
--   - reading: a boundary z : [a̲, ā] → [b̲, b̄] → the boundary with the normalization b̄ = 1 bound as a hypothesis; reason: Section 6 assumes b̄ = 1 without loss of generality (p. 21, by exchanging the roles of the goods); ẑ = 1 above ā presupposes it
--   - encoding: U_A′ and the c.d.f. F → the derivative of U_A (0 at its countably many kinks, a null set); F(a,b) = F((−∞,a] × (−∞,b]); reason: U_A is convex (p. 10), hence differentiable off a countable set; F is concentrated on [0,1]²
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Lemma 2, p. 21

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_bd.hex_1f.Def_ScreeningTollsDamages_IsBoundaryOf

open MeasureTheory

namespace ScreeningTollsDamages

open Mechanism

/-- **Lemma 2** (arXiv:2508.04456v6, Lemma 2, p. 21). Consider a mechanism with a boundary `z`
and A-indirect utility `U_A`. Total welfare under this mechanism is
`U_A(1) − ∫_0^1 U_A′(a) · F(a, ẑ(a)) da` (12).

**Formalization Note** The mechanism is a well-formed (IC), (IR) direct mechanism on `[0, 1]²`
under a nonatomic type distribution `F` (`μ`); total welfare is `∫ u_{a,b}(a, b) dF`. The
boundary `z : [a̲, ā] → [b̲, b̄]` is the mechanism's (`IsBoundaryOf`) with Section 6's
normalization `b̄ = 1` (p. 21). `U_A′` is the derivative of `U_A` (which exists except at
countably many points; `U_A` is convex). -/
theorem lemma_2 (μ : Measure (ℝ × ℝ)) (hμ : IsTypeDist (typeSquare 1) μ) (M : Mechanism)
    (hWF : M.WellFormed (typeSquare 1)) (hIC : M.IsIC (typeSquare 1)) (hIR : M.IsIR (typeSquare 1))
    (ahi : ℝ) (z : ℝ → ℝ) (hz : IsBoundaryOf M ahi 1 z) :
    ∫ q, M.util q q ∂μ =
      indA M 1 - ∫ a in (0 : ℝ)..1, deriv (indA M) a * cdf μ a (zhat (cutA M) ahi z a) := by sorry

end ScreeningTollsDamages
