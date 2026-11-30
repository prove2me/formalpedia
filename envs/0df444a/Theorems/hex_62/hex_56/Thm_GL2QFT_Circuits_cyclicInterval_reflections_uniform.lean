-- Prove2me | Theorems.hex_62.hex_56.Thm_GL2QFT_Circuits_cyclicInterval_reflections_uniform
-- name    : GL2QFT.Circuits.cyclicInterval_reflections_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T05:19:52.901044+00:00
-- url     : https://prove2.me/theorems/625607ee-d649-569c-b10f-c06b60dc2c4a
-- title:
--   Uniform phase reflections for the zero word and cyclic residue interval
-- statement:
--   On the full proposal register, implement both the phase flip at the all-zero word and the phase flip outside the accepted residue interval. The latter predicate checks the high coin bit and compares the low unsigned word with the classically printed modulus. The implementation must restore all scratch wires.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, Appendix C, arbitrary-modulus Fourier transform. The exact amplification construction uses the reflection identity of Brassard, Høyer, Mosca and Tapp, Quantum Amplitude Amplification and Estimation, arXiv:quant-ph/0005055, §2.

import Definitions.hex_cd.hex_b5.Def_GL2QFT_Circuits_CyclicInterval

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicInterval QAlgorithms
open scoped Matrix

theorem GL2QFT.Circuits.cyclicInterval_reflections_uniform (A : CyclicInterval.Data) :
    implements A (zeroReflection A) ∧ implements A (rejectReflection A) := by sorry
