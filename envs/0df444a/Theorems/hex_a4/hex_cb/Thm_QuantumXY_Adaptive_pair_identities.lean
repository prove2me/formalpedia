-- Prove2me | Theorems.hex_a4.hex_cb.Thm_QuantumXY_Adaptive_pair_identities
-- name    : QuantumXY.Adaptive.pair_identities
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T19:39:18.801287+00:00
-- url     : https://prove2.me/theorems/a4cb883f-4490-544b-a70a-10d6f5b29f96
-- title:
--   An adaptive XY pair preserves both polarizations while maximizing its internal reward
-- statement:
--   Let $z,w$ be complex numbers of modulus one and let $k$ be an integer with $0\le k\le269$. Set $u=k/1000$, $\ell=2u^2/(1+u^2)$ and $D=-\operatorname{Re}(\overline z w)$. With
--   $$
--   p_b=(1-\ell)\frac{1+b^2}{1-b^2},\qquad
--   G_k(D)=\max_{b\in\{u,u/2,0\}}\left\{p_b\frac{2b}{1+b^2}|D|+(1-p_b)(2-D)\right\},
--   $$
--   let $\psi$ be the adaptive pair defined using the largest maximizing $b$. Its four amplitudes satisfy
--   $$
--   \begin{aligned}
--   \sum_{x,y\in\{0,1\}}|\psi_{xy}|^2&=1,\\
--   \overline{\psi_{00}}\psi_{10}+\overline{\psi_{01}}\psi_{11}&=(1-\ell)z/2,\\
--   \overline{\psi_{00}}\psi_{01}+\overline{\psi_{10}}\psi_{11}&=(1-\ell)w/2,\\
--   -4\operatorname{Re}(\overline{\psi_{01}}\psi_{10})&=D+G_k(D).
--   \end{aligned}
--   $$
--   Thus the two one-site coherences contract by the same prescribed factor. The unit-weight XY edge has energy $1+D+G_k(D)$, including the identity term. See [Galatan, v2, §2.2](https://doi.org/10.5281/zenodo.25395811).
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/EnhancedPair.lean#L93-L121

import Definitions.hex_37.hex_06.Def_QuantumXYAdaptive
open scoped ComplexConjugate
open QuantumXY.Adaptive

theorem QuantumXY.Adaptive.pair_identities (k : Fin 270) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    let ψ := pair k z w
    let D := -(conj z*w).re
    ‖ψ false false‖^2 + ‖ψ false true‖^2 + ‖ψ true false‖^2 + ‖ψ true true‖^2 = 1 ∧
    conj (ψ false false)*ψ true false + conj (ψ false true)*ψ true true =
      ((1-lossK k : ℝ) : ℂ)*z/2 ∧
    conj (ψ false false)*ψ false true + conj (ψ true false)*ψ true true =
      ((1-lossK k : ℝ) : ℂ)*w/2 ∧
    -4*(conj (ψ false true)*ψ true false).re = D + tentGain k D := by sorry
