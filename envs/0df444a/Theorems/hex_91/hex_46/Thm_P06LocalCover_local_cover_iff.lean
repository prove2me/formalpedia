-- Prove2me | Theorems.hex_91.hex_46.Thm_P06LocalCover_local_cover_iff
-- name    : P06LocalCover.local_cover_iff
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T10:58:59.830892+00:00
-- url     : https://prove2.me/theorems/9146e7f7-01a9-5810-b268-5668a0981956
-- title:
--   Polynomial generation of an affine violation from clause coverage
-- statement:
--   Let $k$ be a nonnegative integer and let $\mathcal C$ be a finite family of Boolean clauses in $k$ variables, with no variable repeated within a clause. For each clause $C$, let $V_C\in\mathbb F_2[x_1,\ldots,x_k]$ be the product of the factors that indicate falsity of its literals. Let $A$ be an affine polynomial over $\mathbb F_2$. Then
--
--   $$A\in\langle V_C:C\in\mathcal C\rangle\quad\Longleftrightarrow\quad\forall a\in\mathbb F_2^k,\ A(a)=1\ \Rightarrow\ \exists C\in\mathcal C:\ V_C(a)=1.$$
--
--   The ideal membership is an exact identity in the free polynomial ring, not merely an identity on the Boolean cube. This local criterion does not assert a polynomial-size certificate for arbitrary CNFs.
-- source:
--   P06 candidate event P06:400; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_29.hex_92.Def_T69P06LocalCover

theorem P06LocalCover.local_cover_iff {k : ℕ} (clauses : Finset (Finset (Fin k × Bool))) (hNoRepeat : P06LocalCover.noRepeatedVariables clauses) (constant : P06LocalCover.F2) (coeff : Fin k → P06LocalCover.F2) : P06LocalCover.generatedByClauses clauses constant coeff ↔ P06LocalCover.coversTargetViolations clauses constant coeff := by sorry
