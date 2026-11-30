-- Prove2me | Theorems.hex_bd.hex_23.Thm_gap_semiprime_two_iff
-- name    : gap_semiprime_two_iff
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:53.540636+00:00
-- url     : https://prove2.me/theorems/bd23775b-e91f-4fba-8bc3-1e48635d3a47
-- title:
--   Gap 2 is exactly the Edenic semiprime
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsGapSemiprime}(2, n) \;\longleftrightarrow\; \mathrm{IsEdenicSemiprime}(n),$$
--   i.e. the gap-$2$ slice of the umbrella predicate is precisely the Edenic
--   semiprime predicate (product of a twin prime pair).
--
--   Both predicates say $\exists\, p$ prime with $p + 2$ prime and $n = p(p+2)$;
--   the only difference is that `IsEdenicSemiprime` bakes the gap $2$ into its
--   definition while `IsGapSemiprime 2` carries it as an argument. The
--   equivalence therefore transports the entire Edenic lemma suite onto the
--   gap-$2$ slice and, conversely, lets every gap-generalized result recover its
--   twin-prime predecessor.
--
--   **Formalization.** A pure definitional reshuffle: `constructor <;> rintro ⟨p,
--   hp, hq, rfl⟩ <;> exact ⟨p, hp, hq, rfl⟩` — each direction unpacks one
--   predicate and repacks the other.
--
--   **Reuse.** Direct — no imports beyond the definitions. It is the bridge to the
--   published `IsEdenicSemiprime` family; the mirror for gap $4$ is
--   `gap_semiprime_four_iff`, the workhorse of all of Family B.
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem gap_semiprime_two_iff (n : ℕ) : IsGapSemiprime 2 n ↔ IsEdenicSemiprime n := by
  sorry
