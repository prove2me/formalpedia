-- Prove2me | Theorems.hex_9f.hex_3e.Thm_GL2QFT_Circuits_cyclicClock_correction_poly
-- name    : GL2QFT.Circuits.cyclicClock_correction_poly
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T06:21:44.723613+00:00
-- url     : https://prove2.me/theorems/9f3e3f19-d1a6-5889-a244-5839ca7411ff
-- title:
--   Reversible nearest-residue subtraction and final exchange
-- statement:
--   In the two-residue and dyadic-clock layout, implement $a\mapsto a-\mathrm{round}(Nj/2^t)\pmod N$ and separately exchange the two residues. Both circuits preserve the clock and clear all arithmetic scratch, including on the highest clock value.
-- source:
--   A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026, phase estimation; R. Cleve and J. Watrous, Fast parallel circuits for the quantum Fourier transform, arXiv:quant-ph/0006004, Section 7.1.

import Definitions.hex_26.hex_3c.Def_GL2QFT_Circuits_CyclicClock
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity

theorem GL2QFT.Circuits.cyclicClock_correction_poly : ∃ s t' : Layers, printed s ∧ printed t' ∧
    ∀ w t N [NeZero N],N≤2^w → ∀ a z : ZMod N, ∀ j : ZMod (order t),
      act (circUnitary (s w t N)) (ket (word w t N a z j))=
        ket (word w t N (a-CyclicFrequency.readout N (order t) j) z j) ∧
      act (circUnitary (t' w t N)) (ket (word w t N a z j))=ket (word w t N z a j) := by sorry
