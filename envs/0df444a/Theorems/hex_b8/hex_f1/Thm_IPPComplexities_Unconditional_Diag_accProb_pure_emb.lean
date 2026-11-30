-- Prove2me | Theorems.hex_b8.hex_f1.Thm_IPPComplexities_Unconditional_Diag_accProb_pure_emb
-- name    : IPPComplexities.Unconditional.Diag.accProb_pure_emb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:53:52.889139+00:00
-- url     : https://prove2.me/theorems/b8f1f349-75aa-56f8-aceb-e745d2b6cc14
-- title:
--   Shallow plans accept a table prover exactly when their code tree does
-- statement:
--   Let $s$ be an interaction plan of depth at most $\lfloor n/16\rfloor$ on inputs of length $n$, let $\mathrm{emb}(s)$ be its code tree (definition `IPPComplexities_Unconditional_DiagLaw`), and let $P$ be a table prover answering the transcript $t$ with bit number $\mathrm{heap}(t)$ of $P$. Then for every $y\in\{0,1\}^n$, the acceptance probability of $s$ on $y$ against $P$ is $1$ if the code tree $\mathrm{emb}(s)$ accepts $y$ against table $P$, and $0$ otherwise.
--
--   This identifies the deterministic plans of a bounded verifier with the code trees enumerated by the diagonal property of Theorem 1.1.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9)

import Definitions.hex_3a.hex_13.Def_IPPComplexities_Unconditional_DiagLaw

namespace IPPComplexities.Unconditional.Diag

/-- Against a table prover, a plan of depth at most `dep n` accepts exactly when its code tree does. -/
theorem accProb_pure_emb {n : ℕ} (y : Input n) (P : ℕ) (s : Plan n) (hs : pdepth s ≤ dep n) :
    accProb (play y (pureProver P) s []) =
      if runCT n (emb s) (idx (inputList y)) P then 1 else 0 := by sorry

end IPPComplexities.Unconditional.Diag
