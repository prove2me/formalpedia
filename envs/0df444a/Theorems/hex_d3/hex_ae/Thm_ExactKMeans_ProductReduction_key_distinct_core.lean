-- Prove2me | Theorems.hex_d3.hex_ae.Thm_ExactKMeans_ProductReduction_key_distinct_core
-- name    : ExactKMeans.ProductReduction.key_distinct_core
-- status  : Proved
-- author  : @milia
-- created : 2026-11-29T10:34:25.836921+00:00
-- url     : https://prove2.me/theorems/d3ae9624-17dd-5276-827c-aaec84a543dd
-- title:
--   Key positions for distinct selectors: existence, uniqueness and core bounds (Lemma 17)
-- statement:
--   Use the Section 5 normalization: $a,b\ge1$, $ab\ge2$, odd $t\ge3$, $N=abt$, $\delta=N^{-5}$, the angle $\alpha$ and radius $r$ of the construction, $\beta=\arcsin\frac1{4a^2\sqrt b}$ and $\theta_i=\arcsin\frac{i+1}{a^2}$. In $\mathbb R^{2b+1}$ with standard frame $e_j,e_j^\perp$ ($j<b$) and axis $\hat e$, selector $i$ has origin $O_i=4(i+1)\hat e$, local frame vectors $E_{ij},E^\perp_{ij}$ and mean direction $\bar E^\perp_i$ (Definition 4). For a state $s$ write $\varphi(s)=2\big(s-\tfrac{t-1}2\big)\alpha$ and $\rho_i(j,s)=-\sin\varphi(s)\,E_{ij}+\cos\varphi(s)\,E^\perp_{ij}$.
--
--   A candidate is a pair of vertices $(i',j',s')$, $(i'',j'',s'')$ with $(i',j')$ of smaller color rank than $(i'',j'')$; then $i'\le i''$. Put $\Delta=i''-i'$.
--
--   Let $i'<i''$ and let $y$ (sign $+$) and $z$ (sign $-$) be the key positions of the candidate, i.e. the published `key` points, defined in this case as a solution of the key equations (12)–(14). Then:
--
--   1. $y$ and $z$ satisfy the key equations;
--   2. they are the only solutions: every $x$ satisfying the key equations of a sign equals the key of that sign;
--   3. every solution $x$ of the key equations satisfies, with $q_1=\langle x-O_{i'},\bar E^\perp_{i'}\rangle$, $q_2=\langle x-O_{i''},\bar E^\perp_{i''}\rangle$ and $H=1/(\sin\psi\sin\beta)$ as above,
--   $$
--   \Big|\langle x-O_{i'},\hat e\rangle-2\Delta\Big|\le\frac1{5N},\quad |q_1|\le\frac1{50},\quad |q_2|\le\frac{22}5\Delta,\quad H\,\big|q_1-q_2-4\Delta\cos\beta\big|\le\frac1{10}.
--   $$
--
--   Item 2 makes the key well defined and is what a program computing it relies on. Item 3 is the quantitative input for the distance bounds of Lemma 17.
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 17, printed p. 38 (PDF 39): the linear system in the case $i'<i''$

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace ExactKMeans.ProductReduction

theorem key_distinct_core (p : Parameters) (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) :
    (∀ sg, KeyEquations p v sg (key p v sg)) ∧
    (∀ sg x, KeyEquations p v sg x → x = key p v sg) ∧
    (∀ sg x, KeyEquations p v sg x →
      let Δ : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
      let Hs : ℝ := 1 / ((Real.sin (p.theta v.1.2.1.1) * Real.cos (p.theta v.1.1.1.1) -
        Real.cos (p.theta v.1.2.1.1) * Real.sin (p.theta v.1.1.1.1)) * Real.sin p.beta)
      let q₁ : ℝ := inner ℝ (x - origin p v.1.1.1.1) (localBarP p v.1.1.1.1)
      let q₂ : ℝ := inner ℝ (x - origin p v.1.2.1.1) (localBarP p v.1.2.1.1)
      |inner ℝ (x - origin p v.1.1.1.1) (axis p) - 2 * Δ| ≤ 1 / 5 * (1 / (p.N : ℝ)) ∧
      |q₁| ≤ 1 / 50 ∧ |q₂| ≤ 22 / 5 * Δ ∧
      Hs * |q₁ - q₂ - Real.cos p.beta * (4 * Δ)| ≤ 1 / 10) := by
  sorry

end ExactKMeans.ProductReduction
