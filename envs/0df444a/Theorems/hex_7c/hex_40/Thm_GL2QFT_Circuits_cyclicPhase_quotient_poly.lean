-- Prove2me | Theorems.hex_7c.hex_40.Thm_GL2QFT_Circuits_cyclicPhase_quotient_poly
-- name    : GL2QFT.Circuits.cyclicPhase_quotient_poly
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T05:50:17.803814+00:00
-- url     : https://prove2.me/theorems/7c4017b2-f0d5-5680-a3fb-6489e3458032
-- title:
--   Clean reversible fixed-point product division
-- statement:
--   For a positive binary modulus fitting in $w$ bits, compute $\lfloor 2^bxy/N\rfloor$ into an initially zero register and clear it on a second application. Implement both directions with the same uniformly printed Clifford+$T$ circuit. All intermediate arithmetic work must be cleared.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, Appendix C. Fixed-point phase arithmetic and phase-gradient application for the arbitrary-modulus Fourier circuit.

import Definitions.hex_b9.hex_37.Def_GL2QFT_Circuits_CyclicPhase
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity

theorem GL2QFT.Circuits.cyclicPhase_quotient_poly : ∃ c : Layers, printed c ∧
    ∀ w b N, 1≤ N → N≤2^w → ∀ x y, x<2^w → y<2^w →
      let u := quotient b N x y
      act (circUnitary (c w b N)) (ket (basis w b x y 0))=ket (basis w b x y u) ∧
      act (circUnitary (c w b N)) (ket (basis w b x y u))=ket (basis w b x y 0) := by sorry
