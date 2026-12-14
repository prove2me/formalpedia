-- Prove2me | Theorems.hex_5e.hex_4b.Thm_CatalyticNC2_l1_cut_scan
-- name    : CatalyticNC2.l1_cut_scan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:23:35.514667+00:00
-- url     : https://prove2.me/theorems/5e4b9d19-ecf7-5315-85b7-c4d9d76e49be
-- title:
--   A register program locating the pivot, the child arcs and the junction cuts of a set
-- statement:
--   This is the contract of the program fragment that, for a set $X$ given by its code and a pivot index $q$, works out the three pieces of the pivot term and the codes needed to address their tables.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$. "Standing conditions" are those of the core program: registers $0$ to $3$ hold $n+2$, $b$, $L$ and the prefix length, the heads are in range, the catalytic head is within the layout and the tape is long enough.
--
--   There are a program and constants $c,k$ such that the following holds for a valid instance and slab depth $b\ge1$. Let $X$ be a set of positions of size $N=2^{j+2}-1$ that is a union of at most $64$ physical intervals, let $\sigma$ be cut states, let $q<N$ and $k'=2^{j+1}-1$. For the concrete listing of $X$, let $x$ be its element at position $q$, let $B$ and $B'$ be the child arcs $B_q$ and $B_{q+k'}$, and let $J$ be the set of junction cuts of the three pieces $B$, $\{x\}$, $B'$. Suppose the standing conditions hold and the registers contain $j+2$, the code of $X$, the code of the states of $\sigma$ at the end cuts of $X$, the index $q$ and a number $\tau$. Then the program terminates within $((L+1)\,n\,2^b)^k$ steps with registers holding
--
--   - the position $x$, the code of $B$, the code of $B'$, and the number of junction cuts $|J|$;
--   - and, for every cut state $t$ that agrees with $\sigma$ outside $J$ and whose states at the cuts of $J$, in increasing order, have code $\tau$: the state numbers of $t$ at the two cuts around $x$, and the codes of the states of $t$ at the end cuts of $B$ and at the end cuts of $B'$.
--
--   The catalytic tape, the output and all registers numbered below $160$ other than the eight result registers are unchanged, and the standing conditions hold again.
--
--   Codes of sets are their end cuts read as digits in base $2^{b+1}$; codes of states are state numbers read as digits in base $2^b$.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 6, Section 3, paragraph "The pivot operator", and p. 8, "Resources and uniformity" (constructing the canonical balanced order of $X$ and its junctions)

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
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Definitions.hex_c3.hex_68.Def_CatalyticNC2_OrderAlg

namespace CatalyticNC2

theorem l1_cut_scan :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (j q : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1)))
            (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)),
            InLevel (j + 2) X → q < X.card →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 5) = j + 2 →
              s.reg (CatalyticMatching.Impl.rg 65) = Nat.ofDigits (2 ^ (b + 1)) (endCuts X) →
              s.reg (CatalyticMatching.Impl.rg 66) =
                Nat.ofDigits (2 ^ b) ((endCuts X).map fun c =>
                  stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) →
              s.reg (CatalyticMatching.Impl.rg 100) = q →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 102) = (ordAlg b X q).val ∧
                  s'.reg (CatalyticMatching.Impl.rg 105) =
                    Nat.ofDigits (2 ^ (b + 1))
                      (endCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)) ∧
                  s'.reg (CatalyticMatching.Impl.rg 107) =
                    Nat.ofDigits (2 ^ (b + 1))
                      (endCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                        (q + (2 ^ (j + 1) - 1)))) ∧
                  s'.reg (CatalyticMatching.Impl.rg 109) =
                    (junctionCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)
                        {ordAlg b X q} ∪
                      junctionCuts
                        (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q ∪ {ordAlg b X q})
                        (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                          (q + (2 ^ (j + 1) - 1)))).card ∧
                  (∀ t : CutStates (2 ^ (b + 1) - 1) (2 ^ b),
                    (∀ c, c ∉ junctionCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)
                          {ordAlg b X q} ∪
                        junctionCuts
                          (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q ∪ {ordAlg b X q})
                          (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                            (q + (2 ^ (j + 1) - 1))) → t c = σ c) →
                    s.reg (CatalyticMatching.Impl.rg 101) =
                      Nat.ofDigits (2 ^ b)
                        (((junctionCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)
                            {ordAlg b X q} ∪
                          junctionCuts
                            (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q ∪ {ordAlg b X q})
                            (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                              (q + (2 ^ (j + 1) - 1)))).sort (· ≤ ·)).map fun c =>
                          stateNum b (t c)) →
                    s'.reg (CatalyticMatching.Impl.rg 103) =
                      stateNum b (t (ordAlg b X q).castSucc) ∧
                    s'.reg (CatalyticMatching.Impl.rg 104) =
                      stateNum b (t (ordAlg b X q).succ) ∧
                    s'.reg (CatalyticMatching.Impl.rg 106) =
                      Nat.ofDigits (2 ^ b)
                        ((endCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q)).map
                          fun c => stateNum b (t ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) ∧
                    s'.reg (CatalyticMatching.Impl.rg 108) =
                      Nat.ofDigits (2 ^ b)
                        ((endCuts (childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1)
                            (q + (2 ^ (j + 1) - 1)))).map
                          fun c => stateNum b (t ⟨min c (2 ^ (b + 1) - 1), by omega⟩))) ∧
                  (∀ r : CatalyticMatching.Impl.Reg, r.val < 160 →
                    (r.val < 102 ∨ 109 < r.val) → s'.reg r = s.reg r) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by sorry

end CatalyticNC2
