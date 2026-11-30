-- Prove2me | Theorems.hex_8a.hex_73.Thm_APSCounting893_Main_uniform_formula_node_evaluation
-- name    : APSCounting893.Main.uniform_formula_node_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:50:03.92271+00:00
-- url     : https://prove2.me/theorems/8a73c4c8-3dfb-5eb0-8206-43ec8d21da20
-- title:
--   Uniform bounded-depth rational formulas have CH node-value access
-- statement:
--   Let $f_x$ be an ordinary polynomial-time uniform family of constant-free rational formulas of depth at most a fixed integer $D$. Input gate $i$ at word $x$ has a rational value represented by an integer numerator $a_{x,i}$ and a positive natural denominator $b_{x,i}$. Suppose the input representation-bit language is at counting level $j$ and both binary lengths are bounded uniformly by $2^{c(|x|+1)^d}$.
--
--   There exists one word-addressed rational data family $G$ whose node value at the code of the root is the actual formula value:
--   $$V_G(\operatorname{code}(x,\varnothing))=f_x\bigl((a_{x,i}/b_{x,i})_i\bigr).$$
--   Its denominators are positive, its data have one uniform exponential binary-length bound, and its representation bits lie at the fixed level
--   $$j+2+4439D.$$
--   All level and height parameters precede all input words. The formula may have exponential fan-in; neither the formula nor its values are expanded by the evaluator. This is the formula form of the arithmetic simulation used in the source coefficient-access proof.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Section 6.1, Lemma 6.1 and its proof, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904; Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4, p. 26.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_formula_node_evaluation
    (f : Word → ConstantFreeRationalFormula Word) (v : Word → Word → RationalPair) (D j c d : ℕ)
    (hUniform : UniformRationalFormulaFamily f)
    (hDepth : ∀ x,(f x).depth≤D)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0<(v x i).2) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+2+4439*D) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,rationalNodeValue G ((encPair encBits (encList encNat)) (x,[]))=(f x).eval (fun i => (v x i).value)) := by sorry
