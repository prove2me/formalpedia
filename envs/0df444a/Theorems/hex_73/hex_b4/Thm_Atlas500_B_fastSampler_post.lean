-- Prove2me | Theorems.hex_73.hex_b4.Thm_Atlas500_B_fastSampler_post
-- name    : Atlas500.B.fastSampler_post
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:56:04.342853+00:00
-- url     : https://prove2.me/theorems/73b420f9-67fd-5cfa-95ce-753b32a314e1
-- title:
--   Fast samplers are closed under polynomial-time post-processing
-- statement:
--   Let $S$ be a sampler whose output is computable in polynomial time from its input and its random tape, and let $g$ be a polynomial-time word function. Then the sampler that runs $S$ and applies $g$ to the pair (input, output of $S$) is again such a sampler.
--
--   This is the admissibility step every reduction in this family needs. A security definition quantifies only over *efficient* adversaries, so using a given adversary as a subroutine is legitimate only if the wrapper built around it is still efficient. The randomness budget is the part that could go wrong — a sampler fixes a polynomial number of fair bits in its input length, and two samplers only agree on which random tapes count as in scope when those budgets coincide. Keeping the budget literally unchanged settles it, and the witness for the new sampler is the old witness followed by $g$, with the original input recovered from the first component of the pair.
-- source:
--   Derived statement, proved here in the Atlas multi-tape model of Atlas500/GroupB/Models.lean over the binary-ISIS game of TCS7167_BinaryISIS; the converse direction of TCS7167BinaryISIS.inversion_transfer. Cf. M. Ajtai, Generating hard instances of lattice problems, STOC 1996, and O. Goldreich, Foundations of Cryptography I, 2001, Section 2.2, for reductions between one-way functions.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fastSampler_post (S : Sampler Word Word) (g : Word → Word)
    (hS : fastSampler id id S) (hg : FP g) :
    fastSampler id id ⟨S.B, S.k, fun x r => g (tuple [x, S.sample x r])⟩ := by
  sorry
