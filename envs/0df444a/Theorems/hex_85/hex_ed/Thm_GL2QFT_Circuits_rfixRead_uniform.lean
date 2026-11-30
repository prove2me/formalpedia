-- Prove2me | Theorems.hex_85.hex_ed.Thm_GL2QFT_Circuits_rfixRead_uniform
-- name    : GL2QFT.Circuits.rfixRead_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T01:58:05.182687+00:00
-- url     : https://prove2.me/theorems/85edea3a-83aa-591e-962a-6fa4c1ebcea5
-- title:
--   Reversible output routing for the QFT label-fixing gate
-- statement:
--   For $q>2$, a uniform polynomial-size Clifford+$T$ circuit family converts an orbit record and output bit to the canonical representation encoding. For a fixed block, the bit selects its Steinberg or determinant label. For a regular block, it selects the physical or unused copy of the principal-series or cuspidal label. The central character is carried through, with clean workspace and the specified operator-norm precision.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573, §6.5, definition and implementation of the label-fixing gate (arXiv v1, Lemma 6.30 and Figure 9). The orbit-tag description adapts the verified Prove2Me formalization GL2QFT.Circuits.canonMbr_Rfix_valid.

import Definitions.hex_f8.hex_28.Def_GL2QFT_Circuits_LabelFixing

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.LabelFixing QAlgorithms

theorem GL2QFT.Circuits.rfixRead_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q) midCode (fun D => gammaExtCode D)
    (fun D => permMat (readOutput D)) := by sorry
