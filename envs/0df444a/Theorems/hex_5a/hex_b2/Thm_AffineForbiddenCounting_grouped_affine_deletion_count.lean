-- Prove2me | Theorems.hex_5a.hex_b2.Thm_AffineForbiddenCounting_grouped_affine_deletion_count
-- name    : AffineForbiddenCounting.grouped_affine_deletion_count
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:34:12.321015+00:00
-- url     : https://prove2.me/theorems/5ab29cf8-920e-5673-91e0-fc2651f1e6cb
-- title:
--   Grouped affine exclusion counts using at most the product of one plus each forbidden-list size
-- statement:
--   In a finite binary vector space, count the solutions Ax=b that avoid the specified forbidden values of each affine observation L_i x + d_i. The count equals a signed sum of affine system solution counts: each group contributes either no further equation or equality to one listed value, with one minus sign per chosen value. The number of terms is exactly the product of one plus the sizes of the lists.
-- source:
--   Formalized research result, inventory entry P08-04.

import Definitions.hex_16.hex_3a.Def_B66P0804
open AffineForbiddenCounting

theorem AffineForbiddenCounting.grouped_affine_deletion_count {G X Y : Type} {V : G → Type} [Fintype G] [DecidableEq G] [Fintype X] [AddCommGroup X] [AddCommGroup Y] [∀ i, AddCommGroup (V i)] [Module AffineForbiddenCounting.K X] [Module AffineForbiddenCounting.K Y] [∀ i, Module AffineForbiddenCounting.K (V i)] (A : X →ₗ[AffineForbiddenCounting.K] Y) (b : Y) (L : (i : G) → X →ₗ[AffineForbiddenCounting.K] V i) (d : (i : G) → V i) (bad : (i : G) → Finset (V i)) : AffineForbiddenCounting.count (fun x => A x = b ∧ ∀ i, L i x + d i ∉ bad i) = ∑ c : AffineForbiddenCounting.Choice bad, (∏ i, AffineForbiddenCounting.sign (c i)) * AffineForbiddenCounting.count (fun x => A x = b ∧ ∀ i, AffineForbiddenCounting.agrees (c i) (L i x + d i)) ∧ Fintype.card (AffineForbiddenCounting.Choice bad) = ∏ i, ((bad i).card + 1) := by sorry
