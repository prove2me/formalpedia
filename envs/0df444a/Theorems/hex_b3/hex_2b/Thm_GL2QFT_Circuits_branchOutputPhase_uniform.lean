-- Prove2me | Theorems.hex_b3.hex_2b.Thm_GL2QFT_Circuits_branchOutputPhase_uniform
-- name    : GL2QFT.Circuits.branchOutputPhase_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T01:44:39.815764+00:00
-- url     : https://prove2.me/theorems/b32b98e0-5fbe-5547-8568-51882b0ec349
-- title:
--   Uniform character phases on oriented root-ratio registers
-- statement:
--   On a split output ratio $r$, the diagonal entry is $\chi_\gamma((1+r)^{-1})$. On a nonsplit ratio it is $\theta_0(r/(1+r))$, for the prescribed extension of $\gamma$. The ratios $r=1$ and $r=-1$ have entry one. A uniform Clifford+$T$ circuit implements this diagonal operator with clean ancillas for every $q>2$.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49, and the implementation in §6.5.3.

import Definitions.hex_83.hex_ea.Def_GL2QFT_Circuits_BranchPhases

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchOutputPhase_uniform :
  UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D => gammaFq2BranchCode D) (fun D => gammaFq2BranchCode D)
    (fun D => Matrix.diagonal (branchOutputPhase D)) := by sorry
