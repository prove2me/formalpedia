-- Prove2me | Theorems.hex_52.hex_cc.Thm_HoltzRH_twisted_L_approx
-- name    : HoltzRH.twisted_L_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-04T14:10:43.064429+00:00
-- url     : https://prove2.me/theorems/52cc99f5-1439-5c43-83b1-58beb04b41e5
-- title:
--   Approximate formula for twisted $L$-functions
-- statement:
--   **Approximate formula.** There is an absolute constant $C$ with the following property. Let $Q = 18480$, let $d$ be a prime with $d \equiv 9239 \pmod Q$, let $\psi$ be a Dirichlet character mod $Q$, and let $\xi = \psi\chi_d$ be its twist by the Legendre symbol $\chi_d = (\cdot/d)$, a character mod $Qd$. Then for every $s$ with $\operatorname{Re} s > 0$ and every integer $V \ge 1$,
--   $$\Bigl| L(s,\xi) - \sum_{n=1}^{V} \xi(n)\, n^{-s} \Bigr| \le C \sqrt{d}\,\log d \,\Bigl(1 + \frac{|s|}{\operatorname{Re} s}\Bigr) V^{-\operatorname{Re} s}.$$
--
--   Here $L(s,\xi)$ is the analytically continued Dirichlet $L$-function (entire, since $\xi$ is nonprincipal). The proof combines the Pólya–Vinogradov bound $\bigl|\sum_{n \le x} \xi(n)\bigr| \ll \sqrt{d}\log d$ with partial summation.
-- source:
--   O. Holtz, The Riemann Hypothesis for humans, arXiv:2612.03144, proof of Lemma 3.1, Step 1 (citing Montgomery–Vaughan, Multiplicative Number Theory I, Thm 9.18; Pólya–Vinogradov with partial summation)

import Definitions.hex_bb.hex_cc.Def_HoltzRH

namespace HoltzRH
open Finset
theorem twisted_L_approx :
    ∃ C : ℝ, ∀ (d : ℕ) (hd : IsAdmissible d) (ψ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re →
      ∀ V : ℕ, 1 ≤ V →
        ‖(haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s -
              ∑ n ∈ Icc 1 V, GRHLean.quadTwist ψ d (n : ZMod (Q * d)) * (n : ℂ) ^ (-s))‖
          ≤ C * Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re) := by
  sorry
end HoltzRH
