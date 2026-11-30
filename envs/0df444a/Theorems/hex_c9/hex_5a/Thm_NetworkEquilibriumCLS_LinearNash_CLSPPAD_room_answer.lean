-- Prove2me | Theorems.hex_c9.hex_5a.Thm_NetworkEquilibriumCLS_LinearNash_CLSPPAD_room_answer
-- name    : NetworkEquilibriumCLS.LinearNash.CLSPPAD.room_answer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:59:43.100127+00:00
-- url     : https://prove2.me/theorems/c95a569a-d466-5d4c-bee9-a410a2b6f18a
-- title:
--   CLS $\subseteq$ PPAD: a fully labelled simplex yields a CLS answer
-- statement:
--   **Sperner's lemma yields a CLS answer.** Let $s$ be a binary string, $M=2^{2|s|+3}$, $p=\mathrm{pq}_s$ and $g=\mathrm{gq}_s$ the (clipped) potential and neighbour map read from $s$, $\varepsilon=\mathrm{epsOf}(s)$, $L=\mathrm{lipOf}(s)$, and $\mathrm{lab}_s$ the Sperner labelling of the order simplex $\Delta_M$ (a point $y$ with pieces $\lambda_0,\dots,\lambda_3$ gets the least $j$ with $\lambda_j>0$ and $M e_j(g(r(y)))\le\lambda_j$). Then:
--
--   1. $\mathrm{lab}_s$ satisfies the Sperner boundary condition on $\Delta_M$: every label is at most $3$, and a point never carries the label of an empty piece;
--   2. if $L>0$ and $L(36L+12)\le\varepsilon M$, then for every complete (fully labelled) Kuhn simplex $R$ of $\Delta_M$ with vertices $v_0,\dots,v_3$, the decoder output $t=\mathrm{ansCLS}(s,(v_0,\dots,v_3))$ is a valid answer at the rational level: either $t=0\,\mathrm{enc}(z)$ with $z\in[0,1]^3$ and
--   $$p(g(z))\ge p(z)-\varepsilon,$$
--   or $t=1\,b\,\mathrm{enc}(z)\,\mathrm{enc}(w)$ with $z,w\in[0,1]^3$ and
--   $$L\,\|z-w\|_\infty<\begin{cases}\|g(z)-g(w)\|_\infty & b=1,\\ |p(z)-p(w)| & b=0.\end{cases}$$
--
--   This is the analytic core of the proof that CLS $\subseteq$ PPAD (Daskalakis–Papadimitriou): in a fully labelled simplex of mesh $1/M$, if $g$ is $L$-Lipschitz between the vertices, then the vertex $x=r(v_0)$ satisfies $\|g(x)-x\|_\infty\le (36L+12)/M\le\varepsilon/L$, so either $x$ is an $\varepsilon$-local optimum of $p$ or $(x,g(x))$ witnesses that $p$ is not $L$-Lipschitz.
--
--   **Formalization Note** Vectors are lists of length $3$; `dist3` is the $\ell_\infty$ distance and `encVector` the platform code of a rational vector.
-- source:
--   Daskalakis–Papadimitriou, Continuous Local Search, SODA 2011, https://doi.org/10.1137/1.9781611973082.62, Section 2 (Theorem: CLS ⊆ PPAD, via Brouwer/Sperner on a fine triangulation); Papadimitriou 1994, On the complexity of the parity argument and other inefficient proofs of existence, JCSS 48(3), Section 3 (Sperner/Brouwer in PPAD, path following on Kuhn's triangulation); Fearnley–Goldberg–Hollender–Savani 2022, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, arXiv:2011.01929, Definition 4 (3D-Continuous-Localopt).

import Definitions.hex_a7.hex_d5.Def_NetworkEquilibriumCLS_LinearNash_CLSPPAD
open ContiguousCake597.Approximate.MEM

namespace NetworkEquilibriumCLS.LinearNash.CLSPPAD

theorem room_answer (s : List Bool) :
    Boundary (Mof s) (fun y : Fin 3 → ℕ => labCLS s ((List.finRange 3).map y)) ∧
    (0 < lipOf s → lipOf s * (36 * lipOf s + 12) ≤ epsOf s * (Mof s : ℚ) →
      ∀ R : Room 3, R.Complete (Mof s) (fun y : Fin 3 → ℕ => labCLS s ((List.finRange 3).map y)) →
        let t := ansCLS s ((List.range 4).map fun j => (List.finRange 3).map (R.vert j))
        (∃ z : Fin 3 → ℚ, t = false :: encVector z ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
            pq s (List.ofFn z) - epsOf s ≤ pq s (gq s (List.ofFn z))) ∨
        (∃ (z w : Fin 3 → ℚ) (which : Bool), t = true :: which :: (encVector z ++ encVector w) ∧
            (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
            lipOf s * dist3 (List.ofFn z) (List.ofFn w) <
              (if which then dist3 (gq s (List.ofFn z)) (gq s (List.ofFn w))
               else |pq s (List.ofFn z) - pq s (List.ofFn w)|))) := by sorry

end NetworkEquilibriumCLS.LinearNash.CLSPPAD
