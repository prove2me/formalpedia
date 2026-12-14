-- Prove2me | Theorems.hex_53.hex_7a.Thm_CatalyticNC2_l1_header
-- name    : CatalyticNC2.l1_header
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:39:13.463004+00:00
-- url     : https://prove2.me/theorems/537aed8b-d216-5e40-a9a9-3bd89ce507e3
-- title:
--   A register program reading the gate count and the output index
-- statement:
--   This is the contract of the part of the core program that parses the header of the instance.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$, a read-only input head, a head on the catalytic tape and an output.
--
--   There are a program and constants $c,k$ such that, from every state satisfying the standing conditions for an input $p\cdot\operatorname{enc}(I)$ of length $n$ with $I$ valid, the program terminates within $n^k$ steps in a state that again satisfies the standing conditions, with register $7$ holding the number of gates of $I$ and register $8$ holding the index of its designated output gate. Every other register numbered below $64$, the catalytic tape and the output are unchanged.
--
--   The core program needs these two numbers to locate the output bit in the top buffer.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, last paragraph (reading out the designated output bit)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec

namespace CatalyticNC2

theorem l1_header :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ) (s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR),
          CoreState pre I b L w c s →
          CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
            (fun s' =>
              s'.reg (CatalyticMatching.Impl.rg 7) = I.gates.length ∧
              s'.reg (CatalyticMatching.Impl.rg 8) = I.output ∧
              (∀ q : CatalyticMatching.Impl.Reg, q.val < 64 → q.val ≠ 7 → q.val ≠ 8 →
                s'.reg q = s.reg q) ∧
              s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
            ((pre ++ I.encode).length ^ k) := by sorry

end CatalyticNC2
