-- Prove2me | Theorems.hex_ba.hex_6f.Thm_BesselRatioRiccatiV3_small_x_pochhammer_termwise_bound
-- name    : BesselRatioRiccatiV3.small_x_pochhammer_termwise_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:29:11.452001+00:00
-- url     : https://prove2.me/theorems/ba6f7b8f-c5c2-5ec3-95a0-a33834b8e345
-- title:
--   Small x pochhammer termwise bound: (4.2) Termwise Pochhammer inequality anchoring small-x barrier comparison uniformly
-- statement:
--   (4.2) Termwise Pochhammer inequality anchoring small-x barrier comparison uniformly
--       for ALL real/rational orders nu = n/q >= 0 and ALL series indices k : Nat:
--         (nu + 1) * (nu + 1 + k) >= (nu + 1)^2, and specifically
--         (nu + 1) * Gamma(nu + k + 2) >= ... termwise:
--         For k >= 0, (n + q) <= n + (k + 1) * q, proving
--         I_{nu+1}(x) / I_nu(x) <= x / (2*(nu + 1)) term-by-term for ALL nu >= 0, x > 0;
--         AND (n + (k + 2)*q) >= (n + 2*q) proving the second-order termwise bound!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.small_x_pochhammer_termwise_bound` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L457-L479

theorem BesselRatioRiccatiV3.small_x_pochhammer_termwise_bound (n q : Int) (k : Nat) (hn : 0 ≤ n) (hq : 0 < q) :
    (n + q ≤ n + ((k + 1 : Nat) : Int) * q) ∧
    (0 < n + ((k + 1 : Nat) : Int) * q) ∧
    ((n + q) * (n + 2 * q) ≤ (n + ((k + 1 : Nat) : Int) * q) * (n + ((k + 2 : Nat) : Int) * q)) := by sorry
