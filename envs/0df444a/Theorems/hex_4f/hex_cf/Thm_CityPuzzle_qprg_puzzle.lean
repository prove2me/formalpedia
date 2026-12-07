-- Prove2me | Theorems.hex_4f.hex_cf.Thm_CityPuzzle_qprg_puzzle
-- name    : CityPuzzle.qprg_puzzle
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T21:00:33.571365+00:00
-- url     : https://prove2.me/theorems/4fcfff52-ac68-58f6-834f-c22ea4cb0915
-- title:
--   Pseudodeterministic quantum PRGs imply one-way puzzles
-- statement:
--   Let $G$ map seeds $k\in K$ to output distributions on $Y$, and suppose $G$ is $\varepsilon$-pseudodeterministic: every seed has an output of probability at least $1-\varepsilon$, with $0\le\varepsilon\le1$. Its puzzle is $y\gets G(k)$ for a uniform $k$, with key $k$; a key $k'$ is accepted with probability $\Pr[G(k')=y]$ (run $G$ once and compare).
--
--   The puzzle is valid with correctness at least $(1-\varepsilon)^2$. For every inverter $A$, the fixed test $D_A(y)=\Pr_{k'\gets A(y)}[G(k')=y]$ takes values in $[0,1]$ and
--   $$\mathrm{Adv}^{\mathrm{puz}}(A)\le\Bigl|\mathbb{E}_k\mathbb{E}_{y\gets G(k)}D_A(y)-\mathbb{E}_{y\gets U_Y}D_A(y)\Bigr|+\frac{|K|}{|Y|}.$$
--   So an expanding pseudodeterministic quantum PRG gives a one-way puzzle.
-- source:
--   Chung–Goldin–Gray, On Central Primitives for Quantum Cryptography with Classical Communication, CRYPTO 2024 (Theorem 17)

import Mathlib
import Definitions.hex_a8.hex_ab.Def_CityPuzzle

namespace CityPuzzle

open scoped BigOperators

/-- **Quantum PRGs ⇒ one-way puzzles** (following Chung–Goldin–Gray, CRYPTO 2024, Theorem 17).
Let `G` be a generator with classical output that is `ε`-pseudodeterministic (every seed has an
output of probability at least `1 − ε`, `0 ≤ ε ≤ 1`). Then `puzzleOfPRG G` is a valid puzzle
with correctness at least `(1 − ε)²`, and for every inverter `A` the fixed test `prgDist G A`
takes values in `[0,1]` and `puzAdv (puzzleOfPRG G) A ≤ prgAdv G (prgDist G A) + |K| / |Y|`.
Pseudodeterminism is used only for correctness. -/
theorem qprg_puzzle {K Y : Type} [Fintype K] [Fintype Y] [Nonempty K] (G : QPRG K Y)
    (hG : ∀ k, IsDist (G.out k)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hpd : ∀ k, ∃ y, 1 - ε ≤ G.out k y) (A : Y → K → ℝ) (hA : IsKernel A) :
    (puzzleOfPRG G).IsValid ∧ (1 - ε) ^ 2 ≤ (puzzleOfPRG G).correctness ∧
      IsProbFn (prgDist G A) ∧
      puzAdv (puzzleOfPRG G) A ≤
        prgAdv G (prgDist G A) + (Fintype.card K : ℝ) / Fintype.card Y := by
  sorry

end CityPuzzle
