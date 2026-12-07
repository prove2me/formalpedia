-- Prove2me | Theorems.hex_bc.hex_a0.Thm_CityPuzzle_penc_puzzle
-- name    : CityPuzzle.penc_puzzle
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T21:00:36.459716+00:00
-- url     : https://prove2.me/theorems/bca003a9-db44-5df6-8422-0eeed248e29a
-- title:
--   Pseudo-encryption implies one-way puzzles
-- statement:
--   Let $E=(\mathrm{Enc},\mathrm{Dec})$ be a symmetric encryption scheme with classical ciphertexts, keys $K$ and messages $M$. Its puzzle samples uniform $k,m$; the puzzle is $(m,\mathrm{Enc}(k,m))$ and the key is $k$, and a key $k'$ is accepted with probability $\Pr[\mathrm{Dec}(k',c)=m]$.
--
--   The puzzle is valid and its correctness equals the decryption correctness of $E$. For every inverter $A$, the fixed tests $D_{m_0}(c)=\Pr_{k'\gets A(m_0,c)}[\mathrm{Dec}(k',c)=m_0]$ take values in $[0,1]$ and
--   $$\mathrm{Adv}^{\mathrm{puz}}(A)\le\mathbb{E}_{m_0,m_1}\Bigl|\mathbb{E}_k\bigl(\Pr[D_{m_0}(\mathrm{Enc}(k,m_0))]-\Pr[D_{m_0}(\mathrm{Enc}(k,m_1))]\bigr)\Bigr|+\frac{|K|}{|M|}.$$
--   So a scheme with keys shorter than messages whose encryptions of any two messages are indistinguishable yields a one-way puzzle.
-- source:
--   Khurana–Tomer, Commitments from Quantum One-Wayness, STOC 2024, https://arxiv.org/abs/2310.11526

import Mathlib
import Definitions.hex_a8.hex_ab.Def_CityPuzzle

namespace CityPuzzle

open scoped BigOperators

/-- **Pseudo-encryption ⇒ one-way puzzles** (Khurana–Tomer, STOC 2024). For a valid symmetric
encryption scheme `E` with classical ciphertexts, `puzzleOfSKE E` is a valid puzzle whose
correctness equals `E`'s decryption correctness, and for every inverter `A` the fixed tests
`skeDist E A m₀` take values in `[0,1]` and
`puzAdv (puzzleOfSKE E) A ≤ 𝔼_{m₀,m₁} encAdv E m₀ m₁ (skeDist E A m₀) + |K| / |M|`.
In particular, a scheme whose keys are much shorter than its messages and whose encryptions
of two messages are indistinguishable yields a one-way puzzle. -/
theorem penc_puzzle {K M C : Type} [Fintype K] [Fintype M] [Fintype C] [Nonempty K]
    [Nonempty M] (E : SKE K M C) (hE : E.IsValid) (A : M × C → K → ℝ) (hA : IsKernel A) :
    (puzzleOfSKE E).IsValid ∧ (puzzleOfSKE E).correctness = E.correctness ∧
      (∀ m₀, IsProbFn (skeDist E A m₀)) ∧
      puzAdv (puzzleOfSKE E) A ≤
        avg (fun m₀ : M => avg (fun m₁ : M => encAdv E m₀ m₁ (skeDist E A m₀))) +
          (Fintype.card K : ℝ) / Fintype.card M := by
  sorry

end CityPuzzle
