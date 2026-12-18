-- Prove2me | Theorems.hex_94.hex_46.Thm_LearnFairAlloc_lemma_2
-- name    : LearnFairAlloc.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:19.535258+00:00
-- url     : https://prove2.me/theorems/944699bd-dd9b-52f6-b2a2-d53b96e3e6bc
-- title:
--   Lemma 2 — every knife-family bundle is its basic bundle plus at most one boundary item
-- statement:
--   Let $k^1$ be a valid knife position (coordinates on the grid $\{1/2,\dots,m+1/2\}$, nondecreasing), and let $k^1,\dots,k^n$, $P^{basic}$ and $R$ be as defined. Then for every configuration $t\in[n]$ and every position $b\in[n]$, either $P(k^t)_b=P^{basic}_b$, or $P(k^t)_b=P^{basic}_b\cup\{r\}$ for some boundary item $r\in R$. In particular this holds for every designated bundle $P(k^{\varphi(i)})_{\sigma(i)}$.
--
--   Differences from the source:
--   - generalization: the designated bundles $P(k^{\varphi(i)})_{\sigma(i)}$ of Lemma 1's bijections $\varphi,\sigma$ → every bundle $P(k^t)_b$ of every configuration, for every valid starting position, with no envy property; reason: the printed proof uses only the knife geometry, and $t=\varphi(i)$, $b=\sigma(i)$ gives the printed lemma.
--   - reading: "any valid knife position" (p. 17, never defined) → grid coordinates that are nondecreasing; reason: the proof needs the knives in order ($k_1\le\dots\le k_{n-1}$), and the paper gives no other definition.
--   - encoding: half-integer knife coordinates and items $1,\dots,m$ → doubled natural coordinates $d_j=2k_{j+1}\in\{1,\dots,2m+1\}$, items `Fin m` (item $x$ at position $x+1$), bundles and configurations indexed by `Fin n`; reason: Lean convention; same instances.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Lemma 2, p. 19 (PDF 20)

import Mathlib
import Definitions.hex_9a.hex_90.Def_LearnFairAlloc_Knife

namespace LearnFairAlloc

/-- Lemma 2 (arXiv:2606.31457v3, p. 19, PDF 20), for every configuration and position: for a valid
starting knife position `k^1` (doubled coordinates `d`), every bundle `P(k^t)_b` of every knife
position of the family is its basic bundle `P^basic_b`, or its basic bundle plus one boundary
item `r ∈ R`. The designated bundles `P(k^{φ(i)})_{σ(i)}` of the paper are the instances
`t = φ(i)`, `b = σ(i)`. -/
theorem lemma_2 (n m : ℕ) (d : Fin (n - 1) → ℕ) (hd : IsValidKnifePos n m d)
    (t b : Fin n) :
    partBundle n m (knifeFamily n m d t) b = basicBundle n m d b ∨
      ∃ r ∈ boundaryItems n m d,
        partBundle n m (knifeFamily n m d t) b = insert r (basicBundle n m d b) := by sorry

end LearnFairAlloc
