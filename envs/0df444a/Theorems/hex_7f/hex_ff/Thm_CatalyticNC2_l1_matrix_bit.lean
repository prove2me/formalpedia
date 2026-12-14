-- Prove2me | Theorems.hex_7f.hex_ff.Thm_CatalyticNC2_l1_matrix_bit
-- name    : CatalyticNC2.l1_matrix_bit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:22:41.772362+00:00
-- url     : https://prove2.me/theorems/7fffa990-0b34-517f-94df-eb7ff37ae949
-- title:
--   A register program computing one entry of a matrix word
-- statement:
--   This is the contract of the program fragment that computes one entry of the transition matrix at one position of the matrix word of a gate.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$. "Standing conditions" are those of the core program: registers $0$ to $3$ hold $n+2$, $b$, $L$ and the prefix length, the heads are in range, the catalytic head is within the layout and the tape is long enough.
--
--   There are a program and constants $c,k$ such that the following holds for a valid instance, slab depth $b\ge1$ and $L$ slabs. Suppose the standing conditions hold and the registers contain a slab $s$ with $1\le s\le L$, a gate $g$, a mode bit, a position $i<2^{b+1}-1$ and two state numbers $u,u'<2^b$. Then the program terminates within $((L+1)\,n\,2^b)^k$ steps with one register holding $1$ if
--
--   - $i<2^b$ and the numeric stack transition of leaf $i$ of the depth-$b$ unfolding of $g$ sends $u$ to $u'$, where the leaf bit is the bit of the gate read by leaf $i$ in the buffer of slab $s$ stored on the tape (mode $1$) or $0$ (mode $0$); or
--   - $i\ge 2^b$ and $u=u'$;
--
--   and holding $0$ otherwise. The catalytic tape, the output and all registers numbered below $160$ other than the result register are unchanged, and the standing conditions hold again.
--
--   By the theorem on entries of matrix words, the result is the entry $M_i(h)_{q,q'}$ for the states numbered $u,u'$ and the vector $h$ given by the mode.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1 ("We compute any entry of $M_i$ on the fly by tracing the path of length at most $b$ ... then reconstructing the stack operations at position $i$")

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
import Definitions.hex_08.hex_eb.Def_CatalyticNC2_StepNum

namespace CatalyticNC2

theorem l1_matrix_bit :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (sl g i u v : ℕ) (mode : Bool), 1 ≤ sl → sl ≤ L → g < I.gates.length →
            i < 2 ^ (b + 1) - 1 → u < 2 ^ b → v < 2 ^ b →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 4) = sl →
              s.reg (CatalyticMatching.Impl.rg 64) = g →
              s.reg (CatalyticMatching.Impl.rg 67) = (if mode then 1 else 0) →
              s.reg (CatalyticMatching.Impl.rg 96) = i →
              s.reg (CatalyticMatching.Impl.rg 97) = u →
              s.reg (CatalyticMatching.Impl.rg 98) = v →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 99) =
                    (if (if i < 2 ^ b then
                          stepNum (slabOp I.gates I.input b g) i
                            (vecBit
                              (if mode then
                                ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                              else 0)
                              (slabGate I.gates b g i)) u = v
                        else u = v) then 1 else 0) ∧
                  (∀ q : CatalyticMatching.Impl.Reg, q.val < 160 → q.val ≠ 99 →
                    s'.reg q = s.reg q) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by sorry

end CatalyticNC2
