-- Prove2me | Theorems.hex_79.hex_ee.Thm_GL2QFT_Circuits_excColumns_gram
-- name    : GL2QFT.Circuits.excColumns_gram
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T02:47:46.911632+00:00
-- url     : https://prove2.me/theorems/79eec083-8d7d-5f3c-9876-4793622eccbf
-- title:
--   Gram matrix of the exceptional target columns
-- statement:
--   For $q>2$, fixed $\gamma$, and any two exponent roots $2\alpha=2\beta=\gamma$, the inner product of the extended target columns $A_\gamma|c_\alpha\rangle$ and $A_\gamma|c_\beta\rangle$ is one if $\alpha=\beta$ and zero otherwise.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B, exceptional correction and exceptional target-column preparation (v1 Lemmas 6.31–6.32 and Figure 10). The Gram argument uses the verified Prove2Me formalization GL2QFT.Supplement.theorem_6_27.

import Definitions.hex_69.hex_3a.Def_GL2QFT_Circuits_ExceptionalReflections

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms

theorem GL2QFT.Circuits.excColumns_gram (D : FieldData) (hq : 2 < D.q) (γ α β : D.Lab)
    (hα : 2*α=γ) (hβ : 2*β=γ) :
    star (target D γ α) ⬝ᵥ target D γ β = if α=β then 1 else 0 := by sorry
