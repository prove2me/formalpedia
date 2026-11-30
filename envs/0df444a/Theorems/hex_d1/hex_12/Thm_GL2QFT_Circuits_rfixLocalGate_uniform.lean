-- Prove2me | Theorems.hex_d1.hex_12.Thm_GL2QFT_Circuits_rfixLocalGate_uniform
-- name    : GL2QFT.Circuits.rfixLocalGate_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T01:58:05.957447+00:00
-- url     : https://prove2.me/theorems/d112d420-38ab-5bc2-8eac-384933fc07ff
-- title:
--   Uniform fixed-orbit rotation and Hadamard on two wires
-- statement:
--   For every $q>2$, a uniform Clifford+$T$ circuit on a control and target qubit, with clean ancillary workspace, applies Hadamard when the control is zero. When the control is one, it applies
--   $$
--   \begin{pmatrix}
--   \sqrt{(q+1)/(2q)} & \sqrt{(q-1)/(2q)}\\
--   \sqrt{(q-1)/(2q)} & -\sqrt{(q+1)/(2q)}
--   \end{pmatrix}.
--   $$
--   The implementation preserves coherent superpositions of the control and has operator-norm error at most $2^{-k}$ with a gate count polynomial in $\log q$ and $k$.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573, §6.5, definition and implementation of the label-fixing gate (arXiv v1, Lemma 6.30 and Figure 9). The orbit-tag description adapts the verified Prove2Me formalization GL2QFT.Circuits.canonMbr_Rfix_valid.

import Definitions.hex_f8.hex_28.Def_GL2QFT_Circuits_LabelFixing

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.LabelFixing QAlgorithms

theorem GL2QFT.Circuits.rfixLocalGate_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
    (fun _ => boolAppCode (fun z : Qubits 1 => z))
    (fun _ => boolAppCode (fun z : Qubits 1 => z)) localGate := by sorry
