-- Prove2me | Theorems.hex_be.hex_f1.Thm_RenyiGapFreeGirth_lemma_6_2
-- name    : RenyiGapFreeGirth.lemma_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:48.660112+00:00
-- url     : https://prove2.me/theorems/bef1e60d-598f-5926-b4e1-33ca42c58ab7
-- title:
--   Lemma 6.2 (A spherical Gram penalty): $R_\infty\succeq0$ and $L_z^*L_z\preceq B_r(I_n+R_\infty)$
-- statement:
--   For the parameters (108) (any $p_0>0$, integer $r\ge1$) and the branch matrices (104), the matrix $R_\infty$ of (122) is positive semidefinite and $L_z^*L_z\preceq B_r(I_n+R_\infty)$ for every $z\in\mathbb C^D$ with $\|z\|_2=1$ (123).
--
--   Differences from the source:
--   - encoding: σ_d through the basis (114) of A_D → uniform measure on the unit sphere of ℝ^{ordered pairs s≠t}, mapped by A_st = ((x_st+x_ts)+i(x_st−x_ts))/2; reason: another orthonormal basis of A_D; the uniform measure on the HS sphere does not depend on the basis
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Lemma 6.2, p. 31

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Lemma 6.2 (A spherical Gram penalty)**, arXiv:2610.06533v1, p. 31.
For the parameters (108) (any `p₀ > 0`, `r ≥ 1`) and the branch matrices (104), the matrix `R_∞` of
(122) is positive semidefinite and `L_z^*L_z ⪯ B_r(Iₙ + R_∞)` for every unit `z ∈ ℂ^D` (123). -/
theorem lemma_6_2 (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    (RInf p0 r).PosSemidef ∧
      ∀ z : Br 2048 8 r → ℂ, ∑ s, ‖z s‖ ^ 2 = 1 →
        LoewnerLE ((testL (Wpar p0 r) z)ᴴ * testL (Wpar p0 r) z)
          ((Brr r : ℂ) • (1 + RInf p0 r)) := by sorry

end RenyiGapFreeGirth
