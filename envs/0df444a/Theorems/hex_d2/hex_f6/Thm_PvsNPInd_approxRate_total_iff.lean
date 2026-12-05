-- Prove2me | Theorems.hex_d2.hex_f6.Thm_PvsNPInd_approxRate_total_iff
-- name    : PvsNPInd.approxRate_total_iff
-- status  : Open
-- author  : @LG
-- created : 2026-12-04T23:32:55.591531+00:00
-- url     : https://prove2.me/theorems/d2f64bee-c7da-5bfe-a121-9dcdc1cc60ec
-- title:
--   Lemma 6: the approximation rate is total iff the language escapes the enumerated class
-- statement:
--   ## Milestone 1 — Lemma 6: totality of the rate ⟺ the separation
--
--   **Statement.** For every language `L` and every canonical enumeration of
--   machines `M`: `ApproxTotal L M ↔ NotInEnum L M`. For $L = \mathrm{SAT}$ and $M$
--   the canonical enumeration of P, the right side is exactly "$\mathrm{P} \neq
--   \mathrm{NP}$".
--
--   Verbatim (Section 3.2): *"For every language L and every class C, $R^C_L$ is a
--   total function iff L $\notin$ C."*
--
--   Modeling: the paper's "$R^C_L$ is total" means the minimum in the definition of
--   `approxRate L M i` always exists; our transcription uses the strong form in
--   which the rate itself *witnesses* the failure of every machine $M_j$, $j \le i$
--   (`ApproxTotal L M := ∀ i, ∀ j ≤ i, ∃ x ≤ approxRate L M i, M j x ≠ L x`).
--
--   Proof strategy (fully provable in Lean): by `Nat.sInf_mem` the infimum of the
--   nonempty set $\{n : \forall j \le i, \exists x \le n, M_j(x) \neq L(x)\}$
--   belongs to the set whenever the set is nonempty; classical case analysis
--   (`not_forall`) on whether every $M_j$ fails somewhere gives both directions.
--   The subtle point is that `approxRate` is defined via `sInf`, which is $0$ for
--   an empty set — if some $M_j$ decides $L$ correctly everywhere then the set is
--   empty for every $i \ge j$, so `ApproxTotal` fails on those $i$; conversely if
--   `NotInEnum` holds then each set is nonempty and `Nat.sInf_mem` gives the
--   witness $x$.
-- source:
--   Ben-David–Halevi, Technion TR #699, Section 3.2, Lemma 6: "For every language L and every class C, R^C_L is a total function iff L notin C"

import Definitions.hex_22.hex_12.Def_pvsnp_indep_core

namespace PvsNPInd

/-- **Lemma 6.** The approximation rate of `L` by the enumerated class is total
(in the strong sense that `approxRate L M i` itself witnesses the failure of every
machine `M j`, `j ≤ i`) if and only if `L` is decided by none of the enumerated
machines — for `L = SAT` and `M` a canonical enumeration of P: iff `P ≠ NP`. -/
theorem approxRate_total_iff (L : ℕ → Bool) (M : ℕ → ℕ → Bool) :
    ApproxTotal L M ↔ NotInEnum L M := by
  sorry

end PvsNPInd
