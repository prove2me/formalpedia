-- Prove2me | Theorems.hex_53.hex_21.Thm_CatalyticNC2_l1_code_check
-- name    : CatalyticNC2.l1_code_check
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:23:11.088137+00:00
-- url     : https://prove2.me/theorems/53216127-b4c1-5f14-9b6a-efcbb3b05d86
-- title:
--   A register program testing whether a number is the code of a set of a level family
-- statement:
--   This is the contract of the program fragment that recognises the codes of the sets of the family $F_j$.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$. "Standing conditions" are those of the core program: registers $0$ to $3$ hold $n+2$, $b$, $L$ and the prefix length, the heads are in range, the catalytic head is within the layout and the tape is long enough.
--
--   There are a program and constants $c,k$ such that the following holds for a valid instance and slab depth $b\ge1$. Suppose the standing conditions hold and the registers contain a level $j\le b+1$ and a number $e<(2^{b+1})^{128}$. Write $e$ in base $2^{b+1}$ with digit list $l$. Then the program terminates within $((L+1)\,n\,2^b)^k$ steps with one register holding the length of $l$ and another holding $1$ if
--
--   1. $l$ has even length, at most $128$;
--   2. $l$ is strictly increasing;
--   3. the number of positions $c<2^{b+1}-1$ for which an odd number of entries of $l$ are at most $c$ equals $2^j-1$;
--
--   and holding $0$ otherwise. The catalytic tape, the output and all registers numbered below $96$ other than the two result registers are unchanged, and the standing conditions hold again.
--
--   By the characterisation of set codes, the flag is $1$ exactly when $e$ is the code of a set of positions of size $2^j-1$ that is a union of at most $64$ physical intervals.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7, Section 4 ("We index each set canonically by its sorted interval endpoints"; "skipping noncanonical entries")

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

theorem l1_code_check :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (j e : ℕ), j ≤ b + 1 → e < (2 ^ (b + 1) - 1 + 1) ^ 128 →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 5) = j →
              s.reg (CatalyticMatching.Impl.rg 65) = e →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 69) =
                    (if ((Nat.digits (2 ^ (b + 1) - 1 + 1) e).length % 2 = 0 ∧
                        (Nat.digits (2 ^ (b + 1) - 1 + 1) e).length ≤ 128 ∧
                        (Nat.digits (2 ^ (b + 1) - 1 + 1) e).Pairwise (· < ·) ∧
                        (∑ c ∈ Finset.range (2 ^ (b + 1) - 1 + 1),
                          if (((Nat.digits (2 ^ (b + 1) - 1 + 1) e).filter (· ≤ c)).length % 2 = 1 ∧
                            c < 2 ^ (b + 1) - 1) then 1 else 0) = 2 ^ j - 1) then 1 else 0) ∧
                  s'.reg (CatalyticMatching.Impl.rg 70) =
                    (Nat.digits (2 ^ (b + 1) - 1 + 1) e).length ∧
                  (∀ q : CatalyticMatching.Impl.Reg, q.val < 96 → q.val ≠ 69 → q.val ≠ 70 →
                    s'.reg q = s.reg q) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by sorry

end CatalyticNC2
