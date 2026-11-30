-- Prove2me | Theorems.hex_be.hex_23.Thm_GL2QFT_Circuits_cyclicPhase_gradient_poly
-- name    : GL2QFT.Circuits.cyclicPhase_gradient_poly
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T05:50:16.225375+00:00
-- url     : https://prove2.me/theorems/be231d57-f5a6-5f1a-a1df-878ec0cfab99
-- title:
--   Dyadic phase gradient with global phase compensation
-- statement:
--   On the encoded word $u$, apply $\exp(2\pi i u/2^b)$ to its basis vector with Euclidean error at most $2^{-b}$. The bound includes every ancillary wire. Circuits and their sizes must be printed in polynomial time in the two unary widths and the binary modulus.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, Appendix C. Fixed-point phase arithmetic and phase-gradient application for the arbitrary-modulus Fourier circuit.

import Definitions.hex_b9.hex_37.Def_GL2QFT_Circuits_CyclicPhase
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity

theorem GL2QFT.Circuits.cyclicPhase_gradient_poly : ∃ c : Layers, printed c ∧
    ∀ w b N, 1≤ N → N≤2^w → ∀ x y u, u<2^(span w b) →
      ‖act (circUnitary (c w b N)) (ket (basis w b x y u)) -
        phase ((u : ℝ)/2^b) • ket (basis w b x y u)‖ ≤ (1/2 : ℝ)^b := by sorry
