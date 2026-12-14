-- Prove2me | Theorems.hex_5a.hex_38.Thm_CatalyticNC2_main_tradeoff
-- name    : CatalyticNC2.main_tradeoff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T06:41:33.488861+00:00
-- url     : https://prove2.me/theorems/5a382d2b-5d44-5c0f-8eb0-5aad68cdd359
-- title:
--   Theorem 1: depth versus clean space tradeoff for catalytic circuit evaluation
-- statement:
--   This is the main tradeoff between circuit depth, slab width, clean space, catalytic space and time.
--
--   There are one deterministic catalytic machine $M$ and one constant $c$ with the following property. Let $I$ be a valid circuit-evaluation instance: an explicit fan-in-2 Boolean circuit all of whose gates have depth at most the stated bound $D$, an input for it, and a designated output gate. Let $b$ be an integer with $1\le b\le D$. Put
--
--   $$x=1^b0\cdot\operatorname{enc}(I),\qquad n=|x|,\qquad L=\lceil D/b\rceil.$$
--
--   Then for every initial catalytic tape $\tau$ of length $(L+1)\,n^{c}\,2^{cb}$, the machine $M$ on input $x$
--
--   1. halts within $n^{c}\,2^{c\,(b+L\lfloor\log_2(b+2)\rfloor)}$ steps;
--   2. outputs exactly the value of the designated output gate;
--   3. keeps its work head on the first $c\,\bigl(\lfloor\log_2 n\rfloor+b+L\lfloor\log_2(b+2)\rfloor\bigr)$ cells of the work tape;
--   4. halts with the catalytic tape equal to $\tau$.
--
--   In the source's notation this is
--
--   $$C=(L+1)\,n^{O(1)}2^{O(b)},\qquad S=O\bigl(\log n+b+L\log(b+2)\bigr),\qquad T=n^{O(1)}2^{O(b+L\log(b+2))}.$$
--
--   Choosing $b$ about $\log n$ yields catalytic logspace evaluation of circuits of depth $O(\log^2 n/\log\log n)$ and evaluation of $\mathsf{NC}^2$ circuits with $O(\log n\log\log n)$ clean bits.
--
--   **Formalization Note** The source's $O(\cdot)$ constants are the single $c$, fixed together with the machine before $b$, the instance and the tape. The parameter $b$ is given to the machine in unary in front of the instance, and $n$ is the length of the whole input, as in the source's "total input and description length". The source's hypothesis $n\ge 2$ holds automatically. Space counts work-tape cells, and the catalytic tape has exactly the stated length.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1, Theorem 1 (restated on p. 8)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates

namespace CatalyticNC2

theorem main_tradeoff :
    ∃ (M : CatalyticMatching.General.Machine) (c : ℕ),
      ∀ (b : ℕ) (I : Instance), I.Valid → 1 ≤ b → b ≤ I.depthBound →
        let x : List Bool := unary b ++ I.encode
        let n : ℕ := x.length
        let L : ℕ := (I.depthBound + (b - 1)) / b
        ∀ τ : List Bool, τ.length = (L + 1) * n ^ c * 2 ^ (c * b) →
          Evaluates M x τ [I.value]
            (c * (Nat.log 2 n + b + L * Nat.log 2 (b + 2)))
            (n ^ c * 2 ^ (c * (b + L * Nat.log 2 (b + 2)))) := by sorry

end CatalyticNC2
