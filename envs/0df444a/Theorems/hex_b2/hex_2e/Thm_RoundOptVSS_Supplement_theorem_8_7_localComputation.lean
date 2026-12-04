-- Prove2me | Theorems.hex_b2.hex_2e.Thm_RoundOptVSS_Supplement_theorem_8_7_localComputation
-- name    : RoundOptVSS.Supplement.theorem_8_7_localComputation
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T10:00:16.251736+00:00
-- url     : https://prove2.me/theorems/b22e16cf-b966-5f06-b6f8-8e747a9865f5
-- title:
--   Theorem 8.7, local computation — Protocol 9's output map runs in polynomial time given programs for Out and Search
-- statement:
--   The local-computation clause of Theorem 8.7 (p. 30 of Liu-Zhang and Masserova, *Round-Optimal Statistical Verifiable Secret Sharing with Polynomial Complexity*, STOC 2027 submission 1405), on its own, in the field-operation cost model `RoundOptVSS.Supplement.Cost`.
--
--   For every polynomial $p$ there is a polynomial $p'$ such that the following holds for all finite fields $\mathbb F\subseteq\mathbb E$, every broadcast-then-decode scheme $S$ with a layout $L$, every key-search function `Search`, every admissibility predicate and every pair of programs computing $S$'s output function `Out` and `Search` within $p(n+\kappa+h+\ell+\text{input size})$ steps at admissible parameters: for every choice of $\lambda$ there is one program computing the output map of the compiled protocol of §8.2 (Protocol 9's local computation) on every compiled state, within $p'(n+\kappa+h+\ell+\text{input size})$ steps, at every valid admissible parameter set of the compiled protocol.
--
--   **Formalization Note.** Only the cost hypotheses on `Out` and `Search` are kept: the security hypotheses of Theorem 8.7 (WSS, broadcast-then-decode, exact search, the good event) are not assumed, and `Search` need not be exact. The polynomial $p'$ is chosen before the fields, the scheme and $\lambda$; the program may depend on them. The clause covers the output map only, not the other honest maps or the communication. The machine has no integer multiplication.
-- source:
--   Liu-Zhang, Masserova, Round-Optimal Statistical Verifiable Secret Sharing with Polynomial Complexity, manuscript (STOC 2027 submission 1405), Theorem 8.7 (local computation clause), p. 30, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1405.pdf

import Definitions.hex_46.hex_ed.Def_RoundOptVSS_Model
import Definitions.hex_17.hex_2d.Def_RoundOptVSS_Supplement_Cost
import Definitions.hex_7c.hex_db.Def_RoundOptVSS_Supplement_KeyUniform
import Definitions.hex_36.hex_79.Def_RoundOptVSS_Supplement_Compiler

namespace RoundOptVSS.Supplement

theorem theorem_8_7_localComputation (p : Polynomial ℕ) :
    ∃ p' : Polynomial ℕ,
      ∀ (𝔽 𝔼 : Type) [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]
        (Msg St Op : Type) (S : BTD 𝔼 Msg St Op) (L : BTDLayout 𝔼 Msg St Op) (Search : SearchFn S)
        (AdmK : Params → Prop) (cOut cSearch : Program),
        OutComputed 𝔽 AdmK S L (fun P => P.n + P.κ + P.h + S.ℓ P) p cOut →
        SearchComputed 𝔽 AdmK S L Search (fun P => P.n + P.κ + P.h + S.ℓ P) p cSearch →
        ∀ (lam : Params → 𝔼),
        ∃ code : Program,
          LocalComputation 𝔽 (compAdm 𝔽 S AdmK lam) (compLayout S L lam) (compiled S Search lam)
            (fun P => P.n + P.κ + P.h + S.ℓ P) p' code := by sorry

end RoundOptVSS.Supplement
