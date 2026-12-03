-- Prove2me | Theorems.hex_95.hex_92.Thm_GL2QFT_Circuits_branchInputPhase_uniform
-- name    : GL2QFT.Circuits.branchInputPhase_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T01:45:06.277213+00:00
-- url     : https://prove2.me/theorems/95925712-a9cf-4ba2-9694-970400a3aa88
-- title:
--   Uniform phase on the repeated-root input of the branching gate
-- statement:
--   On the joint register $(\gamma,t)$, a uniform Clifford+$T$ circuit applies $\chi_\gamma(1/2)$ when the characteristic is odd and $t=1/4$. It fixes every other basis state. This supplies the column phase shared by the split and nonsplit repeated-root outputs.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49, and the implementation in §6.5.3.

import Definitions.hex_83.hex_ea.Def_GL2QFT_Circuits_BranchPhases

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchInputPhase_uniform :
  UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D => gammaFqCode D) (fun D => gammaFqCode D)
    (fun D => Matrix.diagonal (branchInputPhase D)) := by sorry
