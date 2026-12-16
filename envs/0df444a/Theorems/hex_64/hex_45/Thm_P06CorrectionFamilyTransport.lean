-- Prove2me | Theorems.hex_64.hex_45.Thm_P06CorrectionFamilyTransport
-- name    : P06CorrectionFamilyTransport
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T23:44:13.49689+00:00
-- url     : https://prove2.me/theorems/64457daf-8837-5fdc-9cb0-44db90dbf60c
-- title:
--   IPS certificate transport under bounded generator corrections over F₂
-- statement:
--   Work over F₂. Assume every old generator plus a selected new core generator is explicitly expressed as a finite sum of new generators multiplied by input-only polynomials of degree at most m. Then every ordinary polynomial IPS certificate for the old generators can be transformed to a certificate for the new generators, preserving both exact zero and one substitution identities. Its joint total degree before source substitution is at most the old degree times (m+1). The correction identities and degree bounds are hypotheses, not asserted consequences of CNF normalization. The theorem gives no encoding-size, circuit-size or running-time bound and does not settle general VP-IPS. The platform requires a placeholder in the formal statement; the separately submitted proof is what must be checked.
-- source:
--   P06-07:20261215T054606Z:01, conditional generator-correction transport

import Definitions.hex_01.hex_ea.Def_P06Correction

theorem P06CorrectionFamilyTransport {X S T : Type*} (old : S → P06Correction.P X) (new : T → P06Correction.P X) (core : S → T) (index : S → ℕ → T) (q : S → ℕ → P06Correction.P X) (n : S → ℕ) (m : ℕ) (heq : ∀ s, old s + new (core s) = ∑ i ∈ Finset.range (n s), new (index s i) * q s i) (hdegree : ∀ s i, i < n s → (q s i).totalDegree ≤ m) (c : P06Correction.P (X ⊕ S)) (hc0 : MvPolynomial.aeval (P06Correction.weak (X := X) (S := S)) c = 0) (hc1 : MvPolynomial.aeval (P06Correction.strong old) c = 1) : ∃ d : P06Correction.P (X ⊕ T), d.totalDegree ≤ c.totalDegree * (m + 1) ∧ MvPolynomial.aeval (P06Correction.weak (X := X) (S := T)) d = 0 ∧ MvPolynomial.aeval (P06Correction.strong new) d = 1 := by sorry
