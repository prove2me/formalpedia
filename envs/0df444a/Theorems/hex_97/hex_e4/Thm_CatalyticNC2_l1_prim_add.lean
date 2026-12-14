-- Prove2me | Theorems.hex_97.hex_e4.Thm_CatalyticNC2_l1_prim_add
-- name    : CatalyticNC2.l1_prim_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:40:06.785014+00:00
-- url     : https://prove2.me/theorems/97e468d2-e0c8-5b76-9e36-dcc8bab8867e
-- title:
--   A register program for one addition of level operators into a bank
-- statement:
--   This is the contract of the main part of the core program: adding the level operators of one slab and one level into the corresponding bank on the tape.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$, a read-only input head, a head on the catalytic tape and an output.
--
--   There are a balanced system of cyclic orders for every slab depth, a program and constants $c,k$ such that the following holds. Take a state satisfying the standing conditions for an input $p\cdot\operatorname{enc}(I)$ of length $n$ with $I$ valid, slab depth $b\ge1$ and $L$ slabs, in which register $4$ holds a slab number $s$ with $1\le s\le L$, register $5$ holds a level $j$ with $1\le j\le b+1$, and register $6$ holds $0$ or $1$. Then the program terminates within $\bigl((L+1)\,n\,2^b\bigr)^k$ steps in a state that again satisfies the standing conditions and implements the primitive operation $\mathsf{pre}(s,j)$ if register $6$ held $0$, and $\mathsf{post}(s,j)$ if it held $1$. That is, with $Y$ the bank below level $j$ of slab $s$ and $R$ the buffer of slab $s$ as stored on the tape, bank $j$ of slab $s$ (the buffer of slab $s+1$ when $j=b+1$) has received
--
--   $$A_j(Y,0)+A_j(Y,R)\ \ \text{(pre)}\qquad\text{or}\qquad A_j(Y,R)\ \ \text{(post)},$$
--
--   for all gates at once, where $A_j$ is the level-$j$ operator of the slab built from the matrix words of the gates and the chosen cyclic orders. Every other buffer and bank and every unused cell is unchanged, as are the tape length, the output and the registers numbered below $64$.
--
--   **Formalization Note** The cyclic orders are chosen by whoever proves this statement, since the program has to compute them; the statement requires them to form a balanced system.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7, Section 4, paragraphs "Evaluating an affine function in one source call" and "The general d-level algorithm" (steps 1 and 3 of a source call, for every set at the current level and every matrix word in lockstep)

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

theorem l1_prim_add :
    ∃ (ord : (b : ℕ) → Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
      (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      (∀ b, IsBalancedSystem (ord b)) ∧
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (sl j : ℕ) (post : Bool), 1 ≤ sl → sl ≤ L → 1 ≤ j → j ≤ b + 1 →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 4) = sl →
              s.reg (CatalyticMatching.Impl.rg 5) = j →
              s.reg (CatalyticMatching.Impl.rg 6) = (if post then 1 else 0) →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  PrimPost I b L (ord b) (if post then .post sl j else .pre sl j) s s' ∧
                  CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by sorry

end CatalyticNC2
