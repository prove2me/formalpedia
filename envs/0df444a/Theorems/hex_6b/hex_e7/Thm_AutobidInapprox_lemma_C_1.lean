-- Prove2me | Theorems.hex_6b.hex_e7.Thm_AutobidInapprox_lemma_C_1
-- name    : AutobidInapprox.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:13.144624+00:00
-- url     : https://prove2.me/theorems/6be7ed99-dc20-5142-9886-6af045b1bce7
-- title:
--   Lemma C.1 — NAND gadget under γ-approximate signals (corrected: nondegenerate original items)
-- statement:
--   Let $\gamma\in[0,1)$, $\varepsilon>0$, and let $a\ne a'$ be autobidders of an instance $I$ (nonnegative data, $M\ge1$) whose signals are $\gamma$-approximate and are used as reserve prices, in which every item is valued positively by some autobidder or has a positive item reserve price. There is a conservative extension $I'$ of $I$ whose signals are again $\gamma$-approximate, with a new output autobidder $o$, such that in every autobidding equilibrium of $I'$ in which the multipliers $m$ of $a$ and $m'$ of $a'$ lie in $[1,1+\varepsilon]\cup\{M\}$, the output multiplier $\bar m$ satisfies $\bar m\in[1,1+3\varepsilon]$ if $m=m'=M$, and $\bar m=M$ otherwise. No smallness condition on $\varepsilon$ is assumed.
--
--   Differences from the source:
--   - reading: "There is a conservative extension that produces an output autobidder whose multiplier m̄ satisfies, in equilibrium, …" → for every instance I and input autobidders, there exist a conservative extension I' (types, embeddings, data, item reserve prices allowed as in Tables 2-3) and a new autobidder o such that every equilibrium of I' with inputs in [1, 1+ε] ∪ {M} satisfies the output condition; reason: the gadget is built on top of whatever instance contains the input autobidders; reserve prices are a convenience of the paper's model (Remark 2.2)
--   - reading: "This holds even under reserve prices set to some γ-approximate signals per Definition 3.16" → γ ∈ [0, 1); I carries γ-approximate signals as reserve prices and the extension I' carries γ-approximate signals that agree with I's on N × S (item reserve prices of the gadget are kept, the effective reserve being the maximum, footnote 9); reason: 'some' signals: the extension chooses the signals of its new pairs, as the proof does (γ times the value on Items 1-2)
--   - correction: any instance containing the input autobidders → every original item is valued positively by some original autobidder or carries a positive item reserve price; reason: if an original item has value 0 for everybody and no reserve, any new autobidder (value 0) ties at bid 0 and can obtain a share of it, so no extension adding an autobidder is conservative and the lemma fails, e.g. for an instance with the input autobidders and one zero-valued item (any multipliers with zero allocations form an equilibrium). Excluded cases: instances with an item that nobody values and that has no reserve price
--   - reading: "two autobidders" → a ≠ a'; reason: two distinct input autobidders
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma C.1, p. 37 (PDF 39); proof p. 38 (PDF 40)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_81.hex_4f.Def_AutobidInapprox_Extension
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma C.1 (Refinement of Lemma 3.8)** (arXiv:2602.09110v1, pp. 37-38; corrected: every
original item has a positive value or a positive reserve price). Let `γ ∈ [0, 1)`, `ε > 0`, and let
`a ≠ a'` be two autobidders of an instance `I` whose reserve prices are set to `γ`-approximate
signals and in which every item is valued positively by some autobidder or carries a positive item
reserve price. There is a conservative extension `I'` of `I`, again with `γ`-approximate signals as
reserve prices (an item that already has a reserve price keeps the maximum of the two), with a new
output autobidder `o` such that in every autobidding equilibrium of `I'` in which the multipliers
`m` of `a` and `m'` of `a'` lie in `[1, 1 + ε] ∪ {M}`, the output multiplier `m̄` satisfies
`m̄ ∈ [1, 1 + 3ε]` if `m = M` and `m' = M`, and `m̄ = M` otherwise. -/
theorem lemma_C_1 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) {N S : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (hI : I.Valid) (hsig : I.GammaSignals γ)
    (hpos : ∀ j, (∃ i, 0 < I.val i j) ∨ 0 < I.reserve j) (a a' : N) (haa : a ≠ a') :
    ∃ (N' S' : Type) (_ : Fintype N') (_ : Fintype S') (eN : N ↪ N') (eS : S ↪ S')
      (I' : Instance N' S') (o : N'),
      I'.Valid ∧ I'.GammaSignals γ ∧ o ∉ Set.range eN ∧ IsConservativeExt I I' eN eS ∧
      ∀ (m : N' → ℝ) (x : N' → S' → ℝ), I'.IsEquilibrium m x →
        LowOrHigh ε I.M (m (eN a)) → LowOrHigh ε I.M (m (eN a')) →
        ((m (eN a) = I.M ∧ m (eN a') = I.M) → 1 ≤ m o ∧ m o ≤ 1 + 3 * ε) ∧
        (¬ (m (eN a) = I.M ∧ m (eN a') = I.M) → m o = I.M) := by sorry

end AutobidInapprox
