-- Prove2me | Theorems.hex_71.hex_5a.Thm_ProperEqExtensive_L54G_circ_math
-- name    : ProperEqExtensive.L54G.circ_math
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:23:28.805666+00:00
-- url     : https://prove2.me/theorems/715afa48-8615-5dd2-85c0-d57cff658464
-- title:
--   Lemma 5.4: properties of the circuit with symbolic $\varepsilon$
-- statement:
--   Let $\Gamma$ be an extensive-form game with total sequence-form dimension $d$, and let $F_{pl}:[0,1]\times[0,1]^d\to[0,1]^d$ be the circuit of Lemma 5.4 with utility branch $pl$. The branch $pl=\mathrm{true}$ uses the reference-point linearised utilities $\tilde u_i$, and $pl=\mathrm{false}$ uses the exact multilinear utilities. Suppose that whenever $pl=\mathrm{true}$ the linearisation is exact on the product of sequence-form polytopes, that is, $\langle u_i(x),y\rangle=\langle\tilde u_i(x),y\rangle$ for all profiles $x$ and all $y\in X_i$. Then:
--
--   1. $F_{pl}$ is a well-formed circuit with $1+d$ inputs and $d$ outputs that maps the cube $[0,1]^{1+d}$ into $[0,1]^d$;
--   2. for every $\varepsilon\in(0,1]$ and every $x\in[0,1]^d$ with $F_{pl}(\varepsilon,x)=x$, the profile $x$ is an $\varepsilon$-sequentially proper equilibrium in the LP (4) convention: every player plays a point $x_i\in X_i$ with
--   $$x_i[\sigma]\ge(\varepsilon/2)^{d_i},\qquad u_i^*(\sigma)<u_i^*(\sigma')\Rightarrow x_i[\sigma]\le\varepsilon\,x_i[\sigma'];$$
--   3. if $pl=\mathrm{true}$, the circuit is piecewise linear when $\varepsilon$ is treated as a constant: every multiplication gate has an operand that is a rational constant or depends only on $\varepsilon$.
--
--   This is the circuit part of Lemma 5.4, with $\varepsilon$ as a circuit input rather than a fixed constant.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.4 and its proof, p. 14 (PDF p. 16); LP (4), p. 10 (PDF p. 12).

import Mathlib
import Definitions.hex_df.hex_a1.Def_ProperEqExtensive_L54G

namespace ProperEqExtensive.L54G

open ProperEqExtensive

theorem circ_math (Γ : EFG) (pl : Bool) (hpl : pl = true → LinExact Γ) :
    (genW Γ pl).HasShape (1 + Γ.dim) Γ.dim ∧ (genW Γ pl).MapsCube (1 + Γ.dim) Γ.dim ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v : ℕ → ℝ,
        (∀ k, 1 ≤ k → k < 1 + Γ.dim → v k ∈ Set.Icc (0 : ℝ) 1) →
        (∀ o, o < Γ.dim → (genW Γ pl).outVal (Function.update v 0 ε) o = v (1 + o)) →
        Γ.IsEpsSeqProperEqFloor ε (Γ.unflat v)) ∧
      (pl = true → (genW Γ pl).IsPLInParam 0) := by sorry

end ProperEqExtensive.L54G
