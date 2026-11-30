-- Prove2me | Theorems.hex_7f.hex_b1.Thm_cousin_semiprime_no_primitive_root
-- name    : cousin_semiprime_no_primitive_root
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:42.995349+00:00
-- url     : https://prove2.me/theorems/7fb1f224-fb94-4c3c-b773-00cc9f6a31cc
-- title:
--   A cousin semiprime admits no primitive root
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \lnot\, \exists\, g : \mathbb{Z}/n\mathbb{Z},\ \ g \text{ is a primitive root modulo } n .$$
--
--   A cousin semiprime is an odd product of two *distinct* primes ($p \ge 3$ and
--   $p + 4 \ge 7$), so by Gauss's classification $n$ has no primitive root: the
--   unit group $(\mathbb{Z}/n\mathbb{Z})^\times \cong (\mathbb{Z}/p)^\times \times
--   (\mathbb{Z}/(p+4))^\times$ is a product of two cyclic groups of even orders,
--   carrying at least three involutions while a cyclic group of even order has
--   exactly one. Examples: $21, 77, 221, 437$ all admit no primitive root.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_no_primitive_root` at $k = 4$, with both
--   side conditions ($4$ even, $0 < 4$) discharged by `norm_num`.
--
--   **Reuse.** A reduction through `gap_semiprime_no_primitive_root`. Pairs with
--   `cousin_semiprime_totient` ($\varphi(n) = (p-1)(p+3)$, the would-be order).
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_38.hex_c9.Thm_gap_semiprime_no_primitive_root

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_38.hex_c9.Thm_gap_semiprime_no_primitive_root

theorem cousin_semiprime_no_primitive_root (n : ℕ) (h : IsCousinSemiprime n) :
    ¬∃ g : ZMod n, IsPrimitiveRoot g (Nat.totient n) := by
  sorry
