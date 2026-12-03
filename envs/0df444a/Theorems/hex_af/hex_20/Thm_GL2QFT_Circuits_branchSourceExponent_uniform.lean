-- Prove2me | Theorems.hex_af.hex_20.Thm_GL2QFT_Circuits_branchSourceExponent_uniform
-- name    : GL2QFT.Circuits.branchSourceExponent_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T02:13:40.304236+00:00
-- url     : https://prove2.me/theorems/af20da8b-6c5a-5a69-a09e-ef52e901d0f5
-- title:
--   Clean exponent extraction for the split and norm-one torus branches
-- statement:
--   For $q>2$, a uniform polynomial-size quantum circuit converts a tagged field element to its binary exponent while retaining its central character and branch tag. The split exponent is $\log_g a$ modulo $q-1$. On the norm-one branch the exponent is $\log_h(r^{-1})/(q-1)$ modulo $q+1$. The source and target codes represent the same logical basis vector, and all ancillary wires are returned to zero.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573v2, Section 6.5 and Definition 6.19.

import Definitions.hex_e8.hex_7b.Def_GL2QFT_Circuits_BranchFourierCoordinates

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchSourceExponent_uniform :
  UniformlyImplementsOn (fun D => 2 < D.q) (fun D => gammaFq2BranchCode D)
    (fun D x => branchExponentCode D (branchSourceIndex D x))
    (fun _ => 1) := by sorry
