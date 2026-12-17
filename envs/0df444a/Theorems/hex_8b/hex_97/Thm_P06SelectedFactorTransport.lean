-- Prove2me | Theorems.hex_8b.hex_97.Thm_P06SelectedFactorTransport
-- name    : P06SelectedFactorTransport
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-17T02:00:54.20481+00:00
-- url     : https://prove2.me/theorems/8b975e24-3511-593d-920b-697d5be05a43
-- title:
--   Selected-factor transport of polynomial IPS certificates over F₂
-- statement:
--   Suppose every old generator equals a selected new generator multiplied by an input polynomial of total degree at most m. An old ordinary IPS polynomial certificate c satisfying the exact zero and one substitution identities can then be transformed into a new certificate d satisfying the same two identities. Its joint total degree before substitution is at most deg(c) max(1,m+1). The proof explicitly substitutes the selected new source times its factor. This is a conditional generator-factor case; it does not establish full CNF normalization, polynomial circuit-size or running-time bounds, or the general VP-IPS conjecture. The platform requires a placeholder in the formal statement; the actual proof must be checked separately in Submissions.
--
--   A related general bounded generator-correction transport theorem was published earlier: [generator-correction transport](p2m:theorem/64457daf-8837-5fdc-9cb0-44db90dbf60c). The present statement isolates the selected-factor assumption.
-- source:
--   P06-07:20261215T054606Z:01, selected-factor direction

import Definitions.hex_d3.hex_41.Def_P06SelectedFactor

theorem P06SelectedFactorTransport {X S T : Type*} (old : S → P06SelectedFactor.P X) (new : T → P06SelectedFactor.P X) (select : S → T) (factor : S → P06SelectedFactor.P X) (m : ℕ) (hfactor : ∀ s, old s = new (select s) * factor s) (hbound : ∀ s, (factor s).totalDegree ≤ m) (c : P06SelectedFactor.P (X ⊕ S)) (hc0 : MvPolynomial.aeval (P06SelectedFactor.weak (X := X) (S := S)) c = 0) (hc1 : MvPolynomial.aeval (P06SelectedFactor.strong old) c = 1) : ∃ d : P06SelectedFactor.P (X ⊕ T), d.totalDegree ≤ c.totalDegree * max 1 (m + 1) ∧ MvPolynomial.aeval (P06SelectedFactor.weak (X := X) (S := T)) d = 0 ∧ MvPolynomial.aeval (P06SelectedFactor.strong new) d = 1 := by sorry
