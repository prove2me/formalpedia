-- Prove2me | Theorems.hex_6b.hex_85.Thm_QuantumCRNT_T29_secular_imaginary_rigidity
-- name    : QuantumCRNT.T29_secular_imaginary_rigidity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:32:48.65502+00:00
-- url     : https://prove2.me/theorems/6b85ce7b-f979-5820-afa9-38f9453fa1a8
-- title:
--   T29 secular imaginary rigidity: T29: Exact Joukowsky secular imaginary-part rigidity:
-- statement:
--   T29: Exact Joukowsky secular imaginary-part rigidity:
--       Im((x + i*y)^2 + a^2) = 2*x*y vanishes on the right half-plane x > 0 ONLY at y = 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCRNT.T29_secular_imaginary_rigidity` from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L391-L398

theorem QuantumCRNT.T29_secular_imaginary_rigidity (x y : Int) (hx : 0 < x) (him : 2 * x * y = 0) :
    y = 0 := by sorry
