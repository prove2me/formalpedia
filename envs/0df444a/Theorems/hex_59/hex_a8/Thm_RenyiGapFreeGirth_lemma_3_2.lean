-- Prove2me | Theorems.hex_59.hex_a8.Thm_RenyiGapFreeGirth_lemma_3_2
-- name    : RenyiGapFreeGirth.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:09.962749+00:00
-- url     : https://prove2.me/theorems/59a88414-9dce-599f-a912-05b1590ec885
-- title:
--   Lemma 3.2 (Short-word trace matching): girth $D(\nu,Q)>L$ gives $\tau(P_w)=1_{\{w=e\}}$ for $|w|\le L$
-- statement:
--   Let $Q=2h$ be an even prime power (a finite field $\mathbb F_Q$ of even order), $\nu\ge2$, fix any ordering $c_0,\dots,c_{Q-1}$ of $\mathbb F_Q$, and let $P_1,\dots,P_{Q/2}$ be the paired-colour permutation matrices of $D(\nu,Q)$ for the pairs $(c_{2i-2},c_{2i-1})$, with $P_w=\pi(w)$ for $w\in F_{Q/2}$. If $\mathrm{girth}\,D(\nu,Q)>L$, then for every $w\in F_{Q/2}$ with $|w|\le L$,
--   $$\tau_{2Q^\nu}(P_w)=\tau_{F_{Q/2}}(\lambda(w))=1_{\{w=e\}}.\qquad(29)$$
--
--   Differences from the source:
--   - encoding: the representation π(w) (27), (103) → evaluation of the reduced word of w at the generator matrices (inverse letters by matrix inverse); reason: the value of the unique extension of g_i ↦ P_i at w
--   - encoding: girth of a graph (length of a shortest cycle) → SimpleGraph.egirth : ℕ∞ (⊤ for an acyclic graph); reason: girth > L is the same condition; an acyclic graph has girth ∞
--   - encoding: τ_{F_{Q/2}}(λ(w)) = 1{w=e} in the middle of (29) → only the outer equality τ_{2Q^ν}(P_w) = 1{w=e} is stated; reason: the middle term is the definition of the regular trace; the paper's content is the outer equality
--   - encoding: the field F_Q, Q an even prime power, with a fixed ordering c_0, …, c_{Q−1} → any finite field F with card F = 2h and any ordering ord : Fin (2h) ≃ F; reason: a finite field of even order is F_Q with Q a power of 2, unique up to isomorphism; the paper fixes an arbitrary ordering
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Lemma 3.2, p. 9

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_30.hex_1a.Def_RenyiGapFreeGirth_Graph

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Lemma 3.2 (Short-word trace matching)**, arXiv:2610.06533v1, p. 9.
Let `F` be a finite field of even order `Q = 2h`, fix an ordering `c₀, …, c_{Q−1}` of `F` (`ord`)
and pair the colours as `(α_i, β_i) = (c_{2i−2}, c_{2i−1})`. Let `P_i` be the paired-colour
permutation matrices of `D(ν, Q)` (`ν ≥ 2`) and `P_w` the evaluation of `w ∈ F_{Q/2}` (28). If
`girth D(ν, Q) > L`, then `τ_{2Q^ν}(P_w) = τ_{F_{Q/2}}(λ(w)) = 1{w = e}` for every `w` with
`|w| ≤ L` (29). -/
theorem lemma_3_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h ν L : ℕ)
    (hQ : Fintype.card F = 2 * h) (ord : Fin (2 * h) ≃ F) (hν : 2 ≤ ν)
    (hgirth : (L : ℕ∞) < (coordGraph (id : F → F) ν).egirth)
    (w : FreeGroup (Fin h)) (hw : w.norm ≤ L) :
    ntr (wordEval (fun i : Fin h =>
        pairPerm (id : F → F) ν (ord ⟨2 * i.val, by omega⟩) (ord ⟨2 * i.val + 1, by omega⟩)) w) =
      if w = 1 then 1 else 0 := by sorry

end RenyiGapFreeGirth
