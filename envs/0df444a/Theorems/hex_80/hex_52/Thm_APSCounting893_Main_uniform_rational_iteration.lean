-- Prove2me | Theorems.hex_80.hex_52.Thm_APSCounting893_Main_uniform_rational_iteration
-- name    : APSCounting893.Main.uniform_rational_iteration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:59.253898+00:00
-- url     : https://prove2.me/theorems/80527558-5aac-5c52-9f0e-d2f05b003d87
-- title:
--   Fixed-depth uniform rational evaluation in the counting hierarchy
-- statement:
--   Let $F$ be a word-addressed rational data family with positive denominators, bit access at counting level $j$ and a uniform exponential binary-length bound. Let the node tag, child count $N(u)$ and child address $\delta(u,i)$ be computable in ordinary polynomial time on binary encodings. For every fixed number $D$ of parallel arithmetic layers, there exists one data family $G$ with
--   $$V_G(u)=\mathcal A^D(V_F)(u),\qquad G(1^D x)=F(x),$$
--   where $\mathcal A$ performs the specified negation, total reciprocal, finite product or finite sum at each node and retains input or constant nodes.
--
--   The output family has positive denominators, one uniform exponential binary-length bound and bit access at counting level
--   $$j+4439D.$$
--   The layer count, machines, hierarchy level and height constants all precede the input word. Child counts may have exponential numerical value. This gives the fixed-depth arithmetic simulation used in transferring a uniform rational circuit computation into the counting hierarchy.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 and its proof, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Fixed-layer induction for APS submission #893, Theorem 6.4.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_rational_iteration (F tag N : Word → ℕ) (child : Word × ℕ → Word) (D j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hDen : RationalNodeDenominatorsPositive F)
    (hTag : ComputableTidilyInPolyTime tag encBits encNat)
    (hCount : ComputableTidilyInPolyTime N encBits encNat)
    (hChild : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+4439*D) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧ RationalNodeDenominatorsPositive G ∧
      (∀ u,rationalNodeValue G u=rationalNodeIterate F tag N child D u) ∧
      (∀ x,G (List.replicate D true++x)=F x) := by sorry
