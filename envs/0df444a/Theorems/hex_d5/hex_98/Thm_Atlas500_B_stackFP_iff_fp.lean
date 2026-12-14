-- Prove2me | Theorems.hex_d5.hex_98.Thm_Atlas500_B_stackFP_iff_fp
-- name    : Atlas500.B.stackFP_iff_fp
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:14:51.700593+00:00
-- url     : https://prove2.me/theorems/d598c2b3-9e47-5b1f-8b5b-ff4e8c0f7f0c
-- title:
--   Bit-stack programs compute exactly the polynomial-time functions
-- statement:
--   A word function is computable by a bit-stack program within a polynomial clock exactly when it is computable in polynomial time by a multi-tape Atlas machine: `StackFP g ↔ FP g`.
--
--   The bit-stack model replaces tapes by a fixed bank of stacks of bits. A step reads every stack's top at once, and replaces each stack by itself, its tail, or a cons; the output stream is write-only, as in the tape model. One direction — compiling a stack program into a tape machine — was already available. This statement adds the converse, so the two models are interchangeable.
--
--   The simulation keeps, for each tape and each non-blank symbol of the alphabet, two stacks: one for the cells from the head rightwards, one for the cells to its left. A cell is encoded one-hot, so the blank symbol lights no stack and an exhausted stack simply *is* a blank region — the infinite tape needs no separate representation. Because the finite control sees all the tops at once, reading the cells under all heads costs nothing, and a machine step becomes three stack steps: pop every head cell, push what was written, then, on each tape moving left, move one cell across from the left stack. Two preliminary loops turn the input word into the cell encoding of the machine's initial configuration.
--
--   The practical consequence is that the convenient model may be chosen per gadget. Control flow — bounded iteration in particular — is easy with stacks, since a sub-program's state is restored by popping each stack until it is empty, while tape heads are at unknown positions after a run; arithmetic and formatting gadgets are easier on tapes. The equivalence lets a construction use both.
-- source:
--   Derived statement, proved here. Simulation between the bit-stack model of Def_AtlasBitStacks and the Atlas multi-tape model of Atlas500/GroupB/Models.lean, whose output stream is write-only; cf. C. Papadimitriou, Computational Complexity, 1994, Sections 2.3 and 2.5, and J. Hartmanis and R. Stearns, On the computational complexity of algorithms, Trans. AMS 117 (1965), for machine-model robustness.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
open Atlas500.B AtlasBitStacks

theorem Atlas500.B.stackFP_iff_fp (g : Word → Word) : StackFP g ↔ FP g := by
  sorry
