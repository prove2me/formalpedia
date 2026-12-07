-- Prove2me | Theorems.hex_9e.hex_a5.Thm_CityPuzzle_ots_puzzle
-- name    : CityPuzzle.ots_puzzle
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T21:00:33.771635+00:00
-- url     : https://prove2.me/theorems/9ea53bdd-a39d-5306-9336-8d3d3913e049
-- title:
--   One-time signatures imply one-way puzzles
-- statement:
--   Let $O=(\mathrm{Gen},\mathrm{Sign},\mathrm{Vrfy})$ be a signature scheme with at least two messages, and let $\mathrm{other}(m)\ne m$. Its puzzle samples $(vk,sk)\gets\mathrm{Gen}$ and a uniform message $m$. The puzzle is $(vk,m)$ and the key is $\sigma\gets\mathrm{Sign}(sk,m)$; a key $\sigma'$ is accepted with probability $\mathrm{Vrfy}(vk,m,\sigma')$.
--
--   This puzzle is valid, and its correctness equals the scheme's correctness on a uniform message. For every inverter $A$, the fixed one-time forger $\mathrm{forgerOfInv}(A)$ is valid. It picks a uniform $m$, asks for a signature on $\mathrm{other}(m)$, and outputs $(m,A(vk,m))$. Its forging probability is exactly $\mathrm{Adv}^{\mathrm{puz}}(A)$.
-- source:
--   Chung–Goldin–Gray, On Central Primitives for Quantum Cryptography with Classical Communication, CRYPTO 2024 (Theorem 15)

import Mathlib
import Definitions.hex_a8.hex_ab.Def_CityPuzzle

namespace CityPuzzle

open scoped BigOperators

/-- **One-time signatures ⇒ one-way puzzles** (Chung–Goldin–Gray, CRYPTO 2024, Theorem 15).
Let `O` be a valid signature scheme with at least two messages, witnessed by `other` with
`other m ≠ m`. Then `puzzleOfOTS O` is a valid puzzle whose correctness equals the scheme's
correctness on a uniform message, and for every inverter `A` the fixed one-time forger
`forgerOfInv other A` is valid and has exactly the inverter's advantage. (The forger's signing query is never used.) -/
theorem ots_puzzle {VK SK M Sig : Type} [Fintype VK] [Fintype SK] [Fintype M] [Fintype Sig]
    [DecidableEq VK] [DecidableEq M] [Nonempty M] (O : OTS VK SK M Sig) (hO : O.IsValid)
    (other : M → M) (hother : ∀ m, other m ≠ m) (A : VK × M → Sig → ℝ) (hA : IsKernel A) :
    (puzzleOfOTS O).IsValid ∧ (puzzleOfOTS O).correctness = O.correctness ∧
      (forgerOfInv other A).IsValid ∧
      puzAdv (puzzleOfOTS O) A = forgeAdv O (forgerOfInv other A) := by
  sorry

end CityPuzzle
