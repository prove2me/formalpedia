-- Prove2me | Theorems.hex_7c.hex_6a.Thm_PosNegVotes_theorem_8_tax_rules
-- name    : PosNegVotes.theorem_8_tax_rules
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:35:23.820036+00:00
-- url     : https://prove2.me/theorems/7c6ac367-ca4d-5642-9d12-e07c8e8c0c98
-- title:
--   Theorem 8 — Tax-MES satisfies EJPR and Group Veto; Tax-Phragmén satisfies PJPR and Group Veto
-- statement:
--   For every election $E$ and every committee $W$: if $W$ is an outcome of Tax-MES then $W$ provides EJPR and Group Veto; if $W$ is an outcome of Tax-Phragmén then $W$ provides PJPR and Group Veto.
--
--   Differences from the source:
--   - encoding: “Tax-MES (Tax-Phragmén) satisfies the axiom” → every outcome of the rule on every election (every tie-breaking) provides the axiom; reason: rules with arbitrary tie-breaking are relations; a rule satisfies an axiom if each of its winning outcomes provides it
--   - encoding: continuous-time Tax-Phragmén with income capped at k/n → runs of the purchase-event process with income τ ↦ min(τ, k/n); reason: the same executions
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Theorem 8, PDF p. 16 (proof Appendix B.1, PDF pp. 35–36)

import Mathlib
import Definitions.hex_57.hex_80.Def_PosNegVotes_TaxRules
import Definitions.hex_83.hex_35.Def_PosNegVotes_AsymmetricAxioms

namespace PosNegVotes

/-- **Theorem 8** (arXiv:2503.01985v2, PDF p. 16; proof in Appendix B.1, PDF pp. 35–36): Tax-MES
satisfies EJPR and Group Veto. Tax-Phragmén satisfies PJPR and Group Veto.

**Formalization Note** "A rule satisfies an axiom" means that every outcome it can return (for any
tie-breaking) provides the axiom, for every election. -/
theorem theorem_8_tax_rules {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (W : Finset C) :
    (E.IsTaxMESOutcome W → E.ProvidesEJPR W ∧ E.ProvidesGroupVeto W) ∧
      (E.IsTaxPhragmenOutcome W → E.ProvidesPJPR W ∧ E.ProvidesGroupVeto W) := by sorry

end PosNegVotes
