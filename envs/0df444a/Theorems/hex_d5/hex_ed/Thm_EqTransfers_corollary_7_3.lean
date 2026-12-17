-- Prove2me | Theorems.hex_d5.hex_ed.Thm_EqTransfers_corollary_7_3
-- name    : EqTransfers.corollary_7_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:05:07.693188+00:00
-- url     : https://prove2.me/theorems/d5ed8bb6-a358-5350-822b-0e6a5a7ae9b2
-- title:
--   Corollary 7.3 — welfare at least the worst NE's implies M-SETE support; M-SETE exists; optima are supported
-- statement:
--   In a finite game with utilities in $[0,1]$:
--
--   1. every profile whose social welfare is at least that of the worst Nash equilibrium is supported as an M-SETE by some $\tau\in\mathbb R^N$;
--   2. an M-SETE exists;
--   3. every socially optimal profile is supported as an M-SETE.
--
--   Differences from the source:
--   - encoding: social welfare no smaller than that of the worst Nash equilibrium → some mixed Nash equilibrium σ has SW(σ) ≤ SW(π); reason: equivalent because a worst Nash equilibrium exists (the equilibrium set is nonempty and compact)
--   - encoding: socially optimal strategy profile → a profile maximizing SW over all mixed profiles; reason: the paper's meaning (Corollary 5.4)
--   - encoding: players [N], finite action sets A_i → players Fin N, finite nonempty types S i (Δ_{A_i} nonempty), utilities in [0,1] as IsUnitGame; reason: Lean convention; same instances
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Corollary 7.3, p. 22

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_3a.hex_f9.Def_EqTransfers_Mediated

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Corollary 7.3** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Corollary 7.3, p. 22). For any strategy profile `π` whose social welfare is
no smaller than that of the worst Nash equilibrium, there exists `τ ∈ ℝ^N` such that `(π, τ)` is
an M-SETE. In particular, M-SETE always exists and any socially optimal strategy profile can be
supported as an M-SETE in any finite game.

**Formalization Note.** Any finite game with utilities in `[0,1]`. "Social welfare no smaller
than that of the worst Nash equilibrium" is encoded as: some mixed Nash equilibrium `σ`
(`AGT.IsMixedNash`) has `SW(σ) ≤ SW(π)` (equivalent, since a worst Nash equilibrium exists).
"Socially optimal" means maximizing `SW` over all mixed profiles. -/
theorem corollary_7_3 (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u) :
    (∀ π : ∀ i, S i → ℝ, AGT.IsMixedProfile π →
      (∃ σ : ∀ i, S i → ℝ, AGT.IsMixedNash u σ ∧ socialWelfare u σ ≤ socialWelfare u π) →
        ∃ τ : Fin N → ℝ, IsMSETE u π τ) ∧
    (∃ (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ), IsMSETE u π τ) ∧
    (∀ π : ∀ i, S i → ℝ, AGT.IsMixedProfile π →
      (∀ π' : ∀ i, S i → ℝ, AGT.IsMixedProfile π' → socialWelfare u π' ≤ socialWelfare u π) →
        ∃ τ : Fin N → ℝ, IsMSETE u π τ) := by sorry

end EqTransfers
