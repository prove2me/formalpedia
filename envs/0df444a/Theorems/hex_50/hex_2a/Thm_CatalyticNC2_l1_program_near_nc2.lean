-- Prove2me | Theorems.hex_50.hex_2a.Thm_CatalyticNC2_l1_program_near_nc2
-- name    : CatalyticNC2.l1_program_near_nc2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:59:42.134291+00:00
-- url     : https://prove2.me/theorems/502a5ceb-c541-586a-956d-7ba5bc162629
-- title:
--   A logspace register program evaluating circuits of depth $O(\log^2 n/\log\log n)$ catalytically
-- statement:
--   This is the register-program form of the first headline regime: the algorithm itself, before it is compiled to a Turing machine.
--
--   The register language is the one used by the platform's catalytic matching development: a program has a fixed number $R$ of registers holding numbers below $2^w$, a read-only input head, a head on the catalytic tape, and an output; it is built from register arithmetic, head moves, catalytic writes, emits, conditionals and loops.
--
--   Let $a$ be a natural number. There are a number of registers $R\ge 1$, a width constant $c\ge 1$, exponents $e$ and $k$, and one program $P$ with the following property. Let $I$ be a valid circuit-evaluation instance with depth bound $D$ and encoding length $n=|\operatorname{enc}(I)|$, and suppose
--
--   $$D\cdot\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor\le a\,\lfloor\log_2 n\rfloor^{2}.$$
--
--   Then for every initial catalytic tape $\tau$ with $|\tau|\ge n^{e}$, the program $P$, run on input $\operatorname{enc}(I)$ with registers of width $c\,(\lfloor\log_2(n+2)\rfloor+1)$ bits, terminates within $n^{k}$ program steps, leaves the catalytic tape equal to $\tau$, and has output exactly the value of the designated output gate.
--
--   Together with the platform's proved compiler from this language to catalytic Turing machines, this statement implies Theorem 2(1). It isolates what remains to be done for that theorem: writing the algorithm of Sections 2 to 5 as a program and proving it correct.
--
--   **Formalization Note** The catalytic tape may be longer than $n^e$; the program must then leave the extra cells as they are. All registers start at $0$ except register $0$, which holds $n+2$.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1 to 2, Theorem 2, item 1, and its proof on p. 9 (reduction step: the algorithm as a register program)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

theorem l1_program_near_nc2 (a : ℕ) :
    ∃ (R c e k : ℕ) (P : CatalyticMatching.Impl.Prog R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ I : Instance, I.Valid →
        let n : ℕ := I.encode.length
        I.depthBound * Nat.log 2 (Nat.log 2 n) ≤ a * (Nat.log 2 n) ^ 2 →
        ∀ τ : List Bool, n ^ e ≤ τ.length →
          ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
            CatalyticMatching.Impl.Exec I.encode
              (c * CatalyticMatching.General.logBudget n) P
              (CatalyticMatching.Impl.initSt I.encode τ) s' t ∧
            s'.cat = τ ∧ s'.out = [I.value] ∧ t ≤ n ^ k := by sorry

end CatalyticNC2
