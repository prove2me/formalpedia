-- Prove2me | Theorems.hex_7d.hex_b9.Thm_GL2QFT_Circuits_cyclicDyadic_gate_synthesis
-- name    : GL2QFT.Circuits.cyclicDyadic_gate_synthesis
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T06:49:11.963016+00:00
-- url     : https://prove2.me/theorems/7db95f45-635b-5353-af25-3e4b3254a67e
-- title:
--   Uniform Clifford+T lowering of the Hadamard and controlled-phase gates in Shor’s QFT
-- statement:
--   Implement each Hadamard and ordered controlled-phase gate in Shor’s $t$-qubit Fourier circuit on the physical clock. On clean encoded basis states the allowed error is $2^{-16(w+t+2)^2}$ per gate. Implement the final bit reversal exactly and provide polynomial-time printers for the complete gate list and its adjoint.
-- source:
--   P. Shor, SIAM Journal on Computing 26 (1997), Section 4, equations (4.1)–(4.4).

import Definitions.hex_db.hex_d5.Def_GL2QFT_Circuits_CyclicDyadic
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms QAlgorithms.Complexity ShorAlgorithms.QFT
open scoped Matrix

theorem GL2QFT.Circuits.cyclicDyadic_gate_synthesis : ∃ (c : Cells) (r d' : Layers),
    printed (layout c r) ∧ printed d' ∧ ∀ w t N [NeZero N],N≤2^w →
      circUnitary (d' w t N)=(circUnitary (layout c r w t N))ᴴ ∧
      (∀ a z : ZMod N,∀ b : CyclicDyadic.Bits t,act (circUnitary (r w t N)) (ket (frame w t N a z b))=ket (frame w t N a z (bitRev b))) ∧
      ∀ g : Gate t,valid g → ∀ a z : ZMod N,∀ b : CyclicDyadic.Bits t,
        ‖act (circUnitary (c w t N g)) (ket (frame w t N a z b))-
          plane w t N a z (applyGate g (basisState b))‖≤(1/2:ℝ)^(accuracy w t) := by sorry
