-- Prove2me | Theorems.hex_7c.hex_4e.Thm_GL2QFT_Circuits_branchTrivialChar_uniform
-- name    : GL2QFT.Circuits.branchTrivialChar_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T01:44:40.423166+00:00
-- url     : https://prove2.me/theorems/7c4e978d-3142-41f5-ada6-f001fabcd2c6
-- title:
--   Uniform quadratic branching for the trivial character
-- statement:
--   For every $q>2$, a uniform Clifford+$T$ circuit implements $B_0$ from the encoded field element to the split or nonsplit ratio register. Ordinary pairs have equal amplitudes on the split branch and equal negative amplitudes on the nonsplit branch. The exceptional inputs use the Hadamard columns at ratio one.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49, and the implementation in §6.5.3.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchTrivialChar_uniform :
  UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D (t : D.Fq) => D.tagCode (.inl t))
    (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
    (fun D => BgateSub D 0) := by sorry
