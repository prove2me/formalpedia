-- Prove2me | Theorems.hex_66.hex_c2.Thm_GL2QFT_Circuits_branchFrequencyRead_uniform
-- name    : GL2QFT.Circuits.branchFrequencyRead_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T02:13:40.324282+00:00
-- url     : https://prove2.me/theorems/66c2bf77-e2d5-5c3b-870f-3f809a0e1a34
-- title:
--   Reversible decoding of split and norm-one Fourier frequency labels
-- statement:
--   For $q>2$, decode the binary frequency $j$ of a tagged torus Fourier state into the published branch-pair code, coherently in $\gamma$. A split frequency is the label $\delta=j$. A norm-one frequency is lifted to the extension character label $\theta=\theta_0+(q-1)j$. The conversion is uniform in the field data and leaves its work registers clean.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573v2, Section 6.5 and Definition 6.19.

import Definitions.hex_e8.hex_7b.Def_GL2QFT_Circuits_BranchFourierCoordinates

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchFrequencyRead_uniform :
  UniformlyImplementsOn (fun D => 2 < D.q) (fun D y => branchExponentCode D (branchFrequencyIndex D y))
    (fun D => branchPairCode D)
    (fun _ => 1) := by sorry
