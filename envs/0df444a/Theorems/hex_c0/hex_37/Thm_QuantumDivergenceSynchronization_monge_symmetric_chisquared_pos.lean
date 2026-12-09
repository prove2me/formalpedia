-- Prove2me | Theorems.hex_c0.hex_37.Thm_QuantumDivergenceSynchronization_monge_symmetric_chisquared_pos
-- name    : QuantumDivergenceSynchronization.monge_symmetric_chisquared_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:39:17.416425+00:00
-- url     : https://prove2.me/theorems/c037f6bb-1033-51b5-af6c-f0b73def05d3
-- title:
--   Monge symmetric chisquared pos: (10) Exact Monge positivity for non-rank-1 symmetric chi-squared kernel M(a, b) = -(a - b)^2 / (a + b):
-- statement:
--   (10) Exact Monge positivity for non-rank-1 symmetric chi-squared kernel M(a, b) = -(a - b)^2 / (a + b):
--       clearing the positive denominator (a1+b1)(a1+b2)(a2+b1)(a2+b2), the numerator equals
--       4 * (a1 - a2) * (b1 - b2) * (a1*b1*a2 + a1*b1*b2 + a1*a2*b2 + a2*b1*b2) > 0 for a1 > a2 > 0, b1 > b2 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumDivergenceSynchronization.monge_symmetric_chisquared_pos` from `lean/QuantumDivergenceSynchronization.lean` (`ARR-2026-3BSKHCKFX88CJVDF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Quantum Divergence Synchronization Dichotomy: Hurwitz-Dyson beta-Kahler-Monge-Birkhoff Identities, Petz f-Divergences, Pure-State Power-Fidelity T", AIRR.SCIENCE record ARR-2026-3BSKHCKFX88CJVDF, https://airr.science/papers/ARR-2026-3BSKHCKFX88CJVDF/ â€” lean/QuantumDivergenceSynchronization.lean#L143-L158

theorem QuantumDivergenceSynchronization.monge_symmetric_chisquared_pos (a1 a2 b1 b2 : Int)
    (ha : a2 < a1) (ha2 : 0 < a2) (hb : b2 < b1) (hb2 : 0 < b2) :
    0 < 4 * ((a1 - a2) * (b1 - b2)) *
      (a1 * b1 * a2 + a1 * b1 * b2 + a1 * a2 * b2 + a2 * b1 * b2) := by sorry
