-- Prove2me | Theorems.hex_7b.hex_36.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_filter
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_batch_filter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:08:07.461122+00:00
-- url     : https://prove2.me/theorems/7b367096-7dcc-5ea4-a59f-65e1ea13a9ec
-- title:
--   Uniform filtering of supplied oracle-query batches
-- statement:
--   Let $i\ge0$ and let $F$ be a total oracle word computation in $\mathrm{FP}^{\Sigma_i^p}$. Interpret the first output bit, with default false on an empty output, as an acceptance test. There is one total oracle word computation $G$ in the same class such that every finite encoded list is filtered by this test:
--
--   $$G(\langle w_1,\ldots,w_k\rangle)
--   =\langle w_j:\ (F(w_j))_0=1\rangle.$$
--
--   The order and multiplicity of accepted entries are preserved, and the empty list is included. One machine, oracle language and polynomial clock work for all encoded input lists. The computation only tests supplied words; it does not generate a refutation or a witness outside that list. This provides the batch-verification operation used when candidate witnesses are checked in the source's student normalization and advice procedure.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (polynomial parallel-query batches), Section3.1 p20 (verification of candidate witnesses in normalized batches) and Algorithm1 pp21–22. Derived operational closure for uniform oracle verification of a supplied encoded list, with no unprovided search premise.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_batch_filter (i : ℕ) (F : Word → Word) (hF : InFP i F) :
    ∃ G : Word → Word, InFP i G ∧ ∀ l : List Word,
      G (tup l) = tup (l.filter fun w => (F w).headD false) := by sorry
