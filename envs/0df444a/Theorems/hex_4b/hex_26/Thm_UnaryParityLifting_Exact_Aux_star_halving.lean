-- Prove2me | Theorems.hex_4b.hex_26.Thm_UnaryParityLifting_Exact_Aux_star_halving
-- name    : UnaryParityLifting.Exact.Aux.star_halving
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:12.566989+00:00
-- url     : https://prove2.me/theorems/4b26f67e-2e1c-4e2f-adea-a6b3fb9eb40b
-- title:
--   Star-revealing halving bound (3.13)
-- statement:
--   Let $L\subseteq\mathbb F_2^{N\times m}$ be a linear subspace, viewed as vectors $w=(w_1,\dots,w_N)$ with blocks $w_i\in\mathbb F_2^m$. In each block $i$ independently draw $\omega_i$ from a probability law $\nu$ on a finite set $\Omega$, and let $\mathrm{st}(\omega_i)\subseteq[m]$ be the set of starred coordinates of block $i$. Assume every coordinate $j\in[m]$ is starred with probability at least $\delta$, where $0\le\delta\le1$. Put
--   $$L_\sigma=\{w\in L:(w_i)_j=0\text{ whenever }j\in\mathrm{st}(\omega_i)\},\qquad T_\sigma=\{i:w_i\neq0\text{ for some }w\in L_\sigma\}.$$
--   Then for every $R\ge0$,
--   $$\mathbb E_\sigma\big[\mathbf 1\{|T_\sigma|\ge R\}\,|L_\sigma|\big]\le\Big(1-\frac\delta2\Big)^R|L|.$$
--
--   This is Step 3 of the proof of Lemma 3.8 (inequality (3.13) iterated over the counted blocks, giving $\mathbb E_\sigma Z_R\le(1-\delta_g/2)^R|L|$ and then (3.14)).
--
--   **Formalization Note** The subspace is given as a finite set containing $0$ and closed under addition (over $\mathbb F_2$ this is a linear subspace). The event $|T_\sigma|\ge R$ is used; it contains the event $|T_\sigma|>R$ of (3.14).
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, pp.12–13, proof of Lemma 3.8, Step 3, inequalities (3.13)–(3.14)

import Mathlib

namespace UnaryParityLifting.Exact.Aux

theorem star_halving {Ω : Type*} [Fintype Ω] (N m : ℕ) (ν : Ω → ℝ)
    (hν0 : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (st : Ω → Finset (Fin m)) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : ∀ j, δ ≤ ∑ ω, if j ∈ st ω then ν ω else 0)
    (V : Finset (Fin N × Fin m → ZMod 2)) (h0 : (0 : Fin N × Fin m → ZMod 2) ∈ V)
    (hadd : ∀ a ∈ V, ∀ b ∈ V, a + b ∈ V) (R : ℕ) :
    ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) *
      (if R ≤ (Finset.univ.filter (fun i => ∃ w ∈ V,
            (∀ i' j, j ∈ st (σ i') → w (i', j) = 0) ∧ ∃ j, w (i, j) ≠ 0)).card
        then ((V.filter (fun w => ∀ i' j, j ∈ st (σ i') → w (i', j) = 0)).card : ℝ)
        else 0) ≤ (1 - δ / 2) ^ R * V.card := by sorry

end UnaryParityLifting.Exact.Aux
