-- Prove2me | Theorems.hex_7c.hex_1c.Thm_GL2QFT_Circuits_excSlot_uniform
-- name    : GL2QFT.Circuits.excSlot_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T02:47:55.894164+00:00
-- url     : https://prove2.me/theorems/7c1c7edb-d80c-494d-b741-22f56b100b5b
-- title:
--   Uniform coherent reflection for one exceptional root slot
-- statement:
--   Fix the carry bit for doubling $\alpha$ modulo $q-1$. For every field of order $q>2$, implement the corresponding Householder reflection coherently in $\gamma$ in the extended physical representation encoding. If the slot contains a root, reflect through the hyperplane perpendicular to its exceptional normal. An empty slot acts as the identity. The circuit family must have a polynomial-time circuit printer, clean workspace and operator-norm error at most $2^{-k}$.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B, exceptional correction and exceptional target-column preparation (v1 Lemmas 6.31–6.32 and Figure 10). The Gram argument uses the verified Prove2Me formalization GL2QFT.Supplement.theorem_6_27.

import Definitions.hex_69.hex_3a.Def_GL2QFT_Circuits_ExceptionalReflections

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms

theorem GL2QFT.Circuits.excSlot_uniform (b : Bool) : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D => gammaExtCode D) (fun D => gammaExtCode D) (fun D => gate D b) := by sorry
