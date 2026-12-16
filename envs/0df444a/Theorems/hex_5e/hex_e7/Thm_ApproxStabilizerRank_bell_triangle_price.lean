-- Prove2me | Theorems.hex_5e.hex_e7.Thm_ApproxStabilizerRank_bell_triangle_price
-- name    : ApproxStabilizerRank.bell_triangle_price
-- status  : Proved
-- author  : @wdaochen
-- created : 2026-12-16T01:33:53.610625+00:00
-- url     : https://prove2.me/theorems/5ee75c58-1166-5be5-85cd-96c0b58fb8bd
-- title:
--   Triangle price of a Bell encoding after linear stabilizer postselection
-- statement:
--   Let $A,B,C$ be planar sites with $AC=BC=1$ and $AB=2r$, where $0\leq r\leq1$. Let $H,I,J$ be finite index sets of sizes $h,t,j$. All strings below are binary, and $+$ and $\cdot$ denote binary addition and dot product. Let $v$ be any $n$-qubit vector of stabilizer rank $\chi(v)$. Fix any binary linear map
--
--   $$
--   L:\mathbb F_2^{H}\times\mathbb F_2^{I}\times\mathbb F_2^{I}\times\mathbb F_2^{J}
--   \longrightarrow\mathbb F_2^n.
--   $$
--
--   Define a three-party tensor with registers $(a,x)$ at $A$, $y$ at $B$, and $(u,z)$ at $C$ by
--
--   $$
--   T_{(a,x),y,(u,z)}
--   =\mathbf 1_{y=x+u}(-1)^{z\cdot x}
--   \sum_{w\in\mathbb F_2^J}v_{L(a,u,z,w)}.
--   $$
--
--   Its asymptotic planar tensor-network price in the sense of $\mathrm{TP}$ is at most
--
--   $$
--   2t+rh+(1+r)\log_2\chi(v).
--   $$
--
--   For the zero vector, use $\log_2 0=0$ as in Lean. The stabilizers may be entangled, and the coefficients may be arbitrary complex numbers. Neither injectivity of $L$ nor a lower bound on the postselection probability is required.
--
--   This is the single-triangle upper bound used before contracting the two copies in the filtered triangle approach to approximate stabilizer rank.
-- source:
--   Derived here from the triangle cost estimate in §9, “Cost estimates” and “Encoding and contraction”, in the working draft sharp_rank.tex, Proposition 37 (https://prove2.me/theorems/b2dadbb8-c708-556a-97d6-a8bce0dc3ef1). It gives an unconditional asymptotic supply bound for arbitrary binary linear maps. The proof uses product Pauli eigenspaces and does not assume the planar spectral or correlation conjectures.

import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_a2.hex_4b.Def_OAIQ843VT013

open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
open scoped Classical BigOperators

theorem ApproxStabilizerRank.bell_triangle_price
    (H I J : Type) [Fintype H] [Fintype I] [Fintype J]
    (n : ℕ) (v : QState n)
    (L : (((H → ZMod 2) × (I → ZMod 2) × (I → ZMod 2)) × (J → ZMod 2))
      →ₗ[ZMod 2] (Fin n → ZMod 2))
    (a b c : Plane) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hac : dist a c = 1) (hbc : dist b c = 1) (hab : dist a b = 2*r) :
    let A := (H → ZMod 2) × (I → ZMod 2)
    let B := I → ZMod 2
    let C := (I → ZMod 2) × (I → ZMod 2)
    let D := ((Layout.atom a A).prod (Layout.atom b B)).prod (Layout.atom c C)
    let T : (A × B) × C → ℂ := fun z =>
      (∑ w : J → ZMod 2, v (fun i => decide (L ((z.1.1.1,z.2),w) i = 1))) *
        (if z.1.1.2 + z.2.1 = z.1.2 then
          (-1 : ℂ) ^ (∑ i, z.2.2 i * z.1.1.2 i).val else 0)
    TP D T (2 * (Fintype.card I : ℝ) + r * Fintype.card H +
      (1+r) * Real.logb 2 (stabRank v)) := by sorry
