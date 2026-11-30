-- Prove2me | Theorems.hex_c5.hex_a0.Thm_GL2QFT_Circuits_cyclicClock_dyadic_fourier_poly
-- name    : GL2QFT.Circuits.cyclicClock_dyadic_fourier_poly
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T06:38:23.298783+00:00
-- url     : https://prove2.me/theorems/c5a07225-f657-5310-89f3-d8864e45e147
-- title:
--   Inverse Fourier transform on the dyadic clock register
-- statement:
--   For a $t$-qubit clock embedded between two modular residue words and clean workspace, construct the inverse $2^t$-point Fourier transform on the clock. On every encoded basis state the Euclidean error is at most $1/(16\,2^w 2^{2t})$. Supply polynomial-time printers for the circuit and its exact adjoint. The spectator residues and the workspace are included in the norm.
-- source:
--   P. Shor, SIAM Journal on Computing 26 (1997), Section 4, equations (4.1)–(4.4).

import Definitions.hex_26.hex_3c.Def_GL2QFT_Circuits_CyclicClock
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Inverse Fourier transform confined to the dyadic clock, with explicit clean-input error. -/

theorem GL2QFT.Circuits.cyclicClock_dyadic_fourier_poly : ∃ d d' : Layers,printed d ∧ printed d' ∧
    ∀ w t N [NeZero N],N≤2^w → circUnitary (d' w t N)=(circUnitary (d w t N))ᴴ ∧
      ∀ a z : ZMod N,∀ j : ZMod (order t),
        ‖act (circUnitary (d w t N)) (ket (word w t N a z j))-
          ∑ y : ZMod (order t),star (qftModMat (order t) j y) • ket (word w t N a z y)‖≤
          1/(16*(2:ℝ)^w*(order t:ℝ)^2) := by sorry
