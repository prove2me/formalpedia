-- Prove2me | Theorems.hex_92.hex_be.Thm_AutobidInapprox_lemma_3_7
-- name    : AutobidInapprox.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:07.73476+00:00
-- url     : https://prove2.me/theorems/92be1fa8-adf6-5fb6-abfe-e1add8710d5b
-- title:
--   Lemma 3.7 — conservative extensions restrict to equilibria (corrected: original prices are preserved)
-- statement:
--   Let $I'=(N',S',\cdot)$ be a conservative extension of $I=(N,S,\cdot)$ (both with nonnegative data and $M\ge1$): $I'$ agrees with $I$ on $N\times S$ (values, item reserves, signals, $M$), original autobidders never win new items, new autobidders never win original items for any multipliers in $[1,M]$, and every original autobidder faces the same price on every original item in $I'$ as in $I$. Then every equilibrium of $I'$ restricts to an equilibrium of $I$. Item reserve prices and signals are allowed.
--
--   Differences from the source:
--   - correction: the printed no-cross-allocation preconditions → IsConservativeExt also requires the price paid by each original autobidder on each original item to be unchanged; reason: as printed the lemma is false because a new autobidder can set a second price without winning. The counterexample with M = 1.9 and new values (0.5,0) changes the price of item a from 0 to 0.95. Price preservation is the exact missing invariant; the paper's gadgets obtain it by assigning new autobidders value 0 on original items. Excluded cases: extensions that change an original bidder's price on an original item
--   - generalization: instances without reserve prices (Definition 2.1) → instances with item reserve prices and signal reserves, which the extension keeps on N × S; reason: the gadgets of Lemmas 3.8, 3.9, C.1 and C.2 are conservative extensions with reserve prices; for plain instances this is the printed lemma
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 3.7, p. 13 (PDF 15); proof p. 27 (PDF 29)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_81.hex_4f.Def_AutobidInapprox_Extension

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 3.7 (Conservative extension of autobidding instances)** (arXiv:2602.09110v1, p. 13;
corrected: new autobidders do not change prices on original items). Let `I'` be a conservative
extension of `I` (`IsConservativeExt`). Then for every autobidding equilibrium `(m, x)` of `I'`, the restriction
`((m_i)_{i ∈ N}, (x_{ij})_{i ∈ N, j ∈ S})` is an autobidding equilibrium of `I`. Reserve prices and
signals of `I` are allowed. -/
theorem lemma_3_7 {N S N' S' : Type} [Fintype N] [Fintype S] [Fintype N'] [Fintype S']
    (I : Instance N S) (I' : Instance N' S') (eN : N ↪ N') (eS : S ↪ S') (hI : I.Valid)
    (hI' : I'.Valid) (hext : IsConservativeExt I I' eN eS) (m : N' → ℝ) (x : N' → S' → ℝ)
    (heq : I'.IsEquilibrium m x) :
    I.IsEquilibrium (fun i => m (eN i)) (fun i j => x (eN i) (eS j)) := by sorry

end AutobidInapprox
