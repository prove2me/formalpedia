-- Prove2me | Theorems.hex_91.hex_79.Thm_GL2QFT_Circuits_rfixSort_uniform
-- name    : GL2QFT.Circuits.rfixSort_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T01:58:05.881981+00:00
-- url     : https://prove2.me/theorems/9179de0d-c5d9-5dda-a504-ef5bbd945c2f
-- title:
--   Reversible orbit sorting for the QFT label-fixing gate
-- statement:
--   For every field of order $q>2$, one uniform polynomial-size Clifford+$T$ circuit family takes the central character and a split or nonsplit branch label to its orbit record. In the split branch it compares the exponents $\delta$ and $\gamma-\delta$. In the nonsplit branch it compares $k$ and $qk$ modulo $q^2-1$. A fixed nonsplit label is converted to its base-field exponent by division by $q+1$. The circuit retains the order bit and writes the fixed-orbit flag. Its work qubits return to zero up to the prescribed operator-norm error.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573, §6.5, definition and implementation of the label-fixing gate (arXiv v1, Lemma 6.30 and Figure 9). The orbit-tag description adapts the verified Prove2Me formalization GL2QFT.Circuits.canonMbr_Rfix_valid.

import Definitions.hex_f8.hex_28.Def_GL2QFT_Circuits_LabelFixing

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.LabelFixing QAlgorithms

theorem GL2QFT.Circuits.rfixSort_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q) (fun D => branchPairCode D)
    midCode (fun D => permMat (sortInput D)) := by sorry
