-- Prove2me | Theorems.hex_d0.hex_19.Thm_GL2QFT_Circuits_cyclicInterval_proposal_uniform
-- name    : GL2QFT.Circuits.cyclicInterval_proposal_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T05:19:53.02202+00:00
-- url     : https://prove2.me/theorems/d0199367-5310-560e-8020-39403b445895
-- title:
--   A dyadic proposal with prescribed amplitude on the first N residues
-- statement:
--   Construct a uniformly implementable unitary on the word and coin whose zero-input column has amplitude $1/(2\sqrt N)$ at every accepted residue. A construction applies Hadamards on the lowest $\lceil\log_2 N\rceil$ wires and a single real coin rotation with squared zero amplitude $2^{\lceil\log_2 N\rceil}/(4N)$.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, Appendix C, arbitrary-modulus Fourier transform. The exact amplification construction uses the reflection identity of Brassard, Høyer, Mosca and Tapp, Quantum Amplitude Amplification and Estimation, arXiv:quant-ph/0005055, §2.

import Definitions.hex_cd.hex_b5.Def_GL2QFT_Circuits_CyclicInterval

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicInterval QAlgorithms
open scoped Matrix

theorem GL2QFT.Circuits.cyclicInterval_proposal_uniform (A : CyclicInterval.Data) :
    ∃ F : Family A, implements A F ∧ unitary A F ∧ ∀ D, A.P D → ∀ x, good A D x →
      F D x (fun _ => false) = (1/2 : ℂ)*FieldData.isqrt (A.N D) := by sorry
