-- Prove2me | Theorems.hex_52.hex_ab.Thm_OneHalfDeFinetti_example_IV_3
-- name    : OneHalfDeFinetti.example_IV_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:06.784602+00:00
-- url     : https://prove2.me/theorems/52ab87d4-f567-5879-8e2e-77e9b8105dc0
-- title:
--   Example IV.3: for $k=2$, $T_2(\mathcal P^2)$ is a segment, distances to $\mathcal P^2$, and states on $\wedge^2$ are $\ge\frac12$ away
-- statement:
--   Let $d\ge2$, $\rho_{(2)}=\rho^2_{(2)}$, $\rho_{(1^2)}=\rho^2_{(1,1)}$ and $b_{\max}=\tfrac12(1-\tfrac1d)$.
--
--   (a) $s_{(1^2)}(r)=\sum_{i<j}r_ir_j$; on $\mathrm{Spec}_d$ it is at most $b_{\max}$, with equality at $x_d=(\tfrac1d,\dots,\tfrac1d)$.
--
--   (b) The twirled product states $f_2(\mathrm{Spec}_d)$ are exactly $\{a\rho_{(2)}+b\rho_{(1^2)}:a,b\ge0,\ a+b=1,\ b\le b_{\max}\}$, and so is $T_2(\mathcal P^2)=\mathcal P^2\cap W_2$ (a line segment).
--
--   (c) For $a,b\ge0$, $a+b=1$: every $\tau\in\mathcal P^2$ has $\tfrac12\|a\rho_{(2)}+b\rho_{(1^2)}-\tau\|_1\ge\max(0,b-b_{\max})$, and some $\tau\in\mathcal P^2\cap W_2$ attains it.
--
--   (d) Every state $\rho$ supported on $\wedge^2(\mathbb C^d)$ ($\mathrm{antiProj}\,\rho=\rho$) has $\tfrac12\|\rho-\tau\|_1\ge\tfrac12$ for all $\tau\in\mathcal P^2(\mathbb C^d)$.
--
--   Differences from the source:
--   - reading: k = 2 and d arbitrary → d ≥ 2; reason: ρ_(1²) and ∧²(C^d) need d ≥ 2
--   - encoding: "P² ∩ W_2 … being a line segment" → the twirl image twirl '' P² (T_2(P²)) equals the segment; reason: §IV opens (p. 10) with T^k(P^k) = P^k ∩ W^k; the literal claim about f_2(Δ(d)) is stated as well, on f_2(Spec_d)
--   - reading: "any symmetric state with support on Λ²(C^d)" → any state ρ with antiProj ρ = ρ; reason: a state supported on ∧² is automatically permutation-invariant
--   - encoding: "lies at a distance max(0, b − ½(1 − 1/d)) from P² ∩ W_2 … also the minimum distance to P²" → lower bound over all τ ∈ P² and attainment in P² ∩ W_2; reason: the same as the distance to P² being this value, attained by a Werner state
--   - encoding: Spec_d, the d-dimensional spectra → all probability vectors r ∈ ℝ^d in any order; reason: f_k(r) is invariant under permuting r (p. 11); same set of states
--   - encoding: P^k(C^d) defined with probability measures → convex hull of the generating set (tensorPowMix); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Example IV.3, p. 11

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young
import Definitions.hex_af.hex_53.Def_OneHalfDeFinetti_Werner

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Example IV.3** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 11), `k = 2`, `d ≥ 2`, `ρ_{(2)} = ρ^2_{(2)}`, `ρ_{(1²)} = ρ^2_{(1,1)}`:
(a) `s_{(1²)}(r) = ∑_{i<j} r_i r_j`, and on `Spec_d` it is at most `½(1 − 1/d)`, with equality at `x_d = (1/d, …, 1/d)`;
(b) the twirled product states `f_2(Spec_d)`, and also `T_2(P²) = P² ∩ W_2`, are the segment
`{a ρ_{(2)} + b ρ_{(1²)} : a, b ≥ 0, a + b = 1, b ≤ ½(1 − 1/d)}`;
(c) for `a, b ≥ 0`, `a + b = 1`, the distance of `a ρ_{(2)} + b ρ_{(1²)}` to `P²` is `max(0, b − ½(1 − 1/d))`, attained in
`P² ∩ W_2`; (d) every state supported on `∧²(ℂ^d)` has distance at least `½` to `P²` (half trace norm). -/
theorem example_IV_3 (d : ℕ) (hd : 2 ≤ d) :
    let sh2 : Fin d → ℕ := fun i => if (i : ℕ) = 0 then 2 else 0
    let sh11 : Fin d → ℕ := fun i => if (i : ℕ) < 2 then 1 else 0
    let ρ2 := wernerExtreme d 2 sh2
    let ρ11 := wernerExtreme d 2 sh11
    let bmax : ℝ := (1 / 2) * (1 - 1 / (d : ℝ))
    ((∀ r : Fin d → ℝ, schur d sh11 r = ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i < j), r i * r j) ∧
      (∀ r ∈ Spec d, schur d sh11 r ≤ bmax) ∧ schur d sh11 (vertexX d d) = bmax) ∧
    (twirledProduct d 2 '' Spec d =
        {X | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ b ≤ bmax ∧ X = (a : ℂ) • ρ2 + (b : ℂ) • ρ11} ∧
      twirl d 2 '' tensorPowMix (Fin d) 2 =
        {X | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ b ≤ bmax ∧ X = (a : ℂ) • ρ2 + (b : ℂ) • ρ11}) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (∀ τ ∈ tensorPowMix (Fin d) 2, max 0 (b - bmax) ≤ tdist ((a : ℂ) • ρ2 + (b : ℂ) • ρ11) τ) ∧
      ∃ τ ∈ tensorPowMix (Fin d) 2 ∩ wernerSet d 2,
        tdist ((a : ℂ) • ρ2 + (b : ℂ) • ρ11) τ = max 0 (b - bmax)) ∧
    (∀ ρ : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ, WildeQIT.IsDensityOperator ρ →
      antiProj (Fin d) 2 * ρ = ρ → ∀ τ ∈ tensorPowMix (Fin d) 2, (1 / 2 : ℝ) ≤ tdist ρ τ) := by sorry

end OneHalfDeFinetti
