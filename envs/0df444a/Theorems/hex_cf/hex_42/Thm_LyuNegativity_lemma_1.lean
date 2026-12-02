-- Prove2me | Theorems.hex_cf.hex_42.Thm_LyuNegativity_lemma_1
-- name    : LyuNegativity.lemma_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T17:56:02.747177+00:00
-- url     : https://prove2.me/theorems/cf428a1a-de06-587d-9370-7fdbe5470c4e
-- title:
--   Lemma 1 (row dominance)
-- statement:
--   Let $0\le P\le I$ on $A\otimes B$ and $0\le Q\le I$ on $A\otimes C$, let $p,q\ge0$ with $p^2+q^2\le1$, and let $w_i$ ($i$ an index of $A$) be unit vectors in $B\otimes C$. With $Z_{ij}=p\,P_{ij}\otimes I+q\,I\otimes Q_{ij}$, $M_{ii}=\langle w_i|Z_{ii}|w_i\rangle$ and $M_{ij}=\tfrac12+\mathrm{Re}\langle w_j|Z_{ij}|w_i\rangle$ ($i\ne j$), every row satisfies $M_{ii}+\sum_{j\in S}M_{ij}\ge0$ for every set $S$ of indices not containing $i$. (The paper states it for the Schmidt vectors; only $\|w_i\|=1$ is needed.)
-- source:
--   L. Lyu, Quantum Negativity Is Monogamous, arXiv:2611.40361v1 (30 Nov 2026), https://arxiv.org/abs/2611.40361 p. 2, Lemma 1

import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
import Mathlib

open Matrix Finset
open scoped ComplexOrder

namespace LyuNegativity
theorem lemma_1 {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ)
    (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hIQ : (1 - Q).PosSemidef)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1)
    (w : a → (b × c → ℂ)) (hw : ∀ j, star (w j) ⬝ᵥ w j = 1)
    (i : a) (S : Finset a) (hiS : i ∉ S) :
    0 ≤ Mmat P Q p q w i i + ∑ j ∈ S, Mmat P Q p q w i j := by sorry
end LyuNegativity
