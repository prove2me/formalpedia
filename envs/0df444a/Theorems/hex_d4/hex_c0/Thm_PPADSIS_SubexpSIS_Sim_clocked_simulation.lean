-- Prove2me | Theorems.hex_d4.hex_c0.Thm_PPADSIS_SubexpSIS_Sim_clocked_simulation
-- name    : PPADSIS.SubexpSIS.Sim.clocked_simulation
-- status  : Proved
-- author  : @arka
-- created : 2026-12-01T23:31:51.681063+00:00
-- url     : https://prove2.me/theorems/d4c09ecf-7734-5ec4-b195-36707b82ba9f
-- title:
--   Clocked simulation of a multi-stack Turing machine is polynomial time
-- statement:
--   Clocked simulation of a Turing machine is polynomial time.
--
--   Let $N$ be a fixed multi-stack Turing machine with Boolean input and output alphabets (Mathlib's `TM2ComputableAux Bool Bool`). Then there is a function
--   $$f:\{1\}^*\times\{0,1\}^*\to\{0,1\}^*$$
--   that is computable in polynomial time in the sense of the `Automatic.Poly` library, such that for every clock $1^T$, every input $w$ and every output $y$: if $N$, started on $w$, halts within $T_0$ steps with output $y$ and $T_0\le T$, then
--   $$f(1^T,w)=y.$$
--
--   This turns any machine with a known time bound into a polynomial-time function of (clock, input), so running times given only on some inputs (for instance on honest inputs of a cryptographic scheme, as in `TimeBoundedOn`) can be used inside `Automatic.Poly` constructions, such as uniform circuit families.
--
--   **Formalization Note** The clock is given in unary as a list of units. The machine may have infinite stack alphabets; the simulation encodes the finitely many symbols that the machine's program can push or read from the input.
-- source:
--   Formalization infrastructure for Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript sha256 17abad73…): used to make the algorithms of §4 (uuSNARGs, tree puzzles) polynomial-time functions in the proof of Corollary 4.8

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

namespace PPADSIS.SubexpSIS.Sim
open OAI.MetricKMedian.Binary.Automatic

theorem clocked_simulation (N : Turing.TM2ComputableAux Bool Bool) :
    ∃ f : List Unit × List Bool → List Bool, Poly f ∧
      ∀ (u : List Unit) (w y : List Bool) (T : ℕ),
        Turing.TM2OutputsInTime N.tm (w.map N.inputAlphabet.invFun) (some (y.map N.outputAlphabet.invFun)) T →
        T ≤ u.length → f (u, w) = y := by sorry

end PPADSIS.SubexpSIS.Sim
