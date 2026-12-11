-- Prove2me | Theorems.hex_7e.hex_41.Thm_QuantumCRNT_T15_L2_EP_discriminant
-- name    : QuantumCRNT.T15_L2_EP_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:31:54.906745+00:00
-- url     : https://prove2.me/theorems/7e41d6d8-dae9-528b-812a-5a3f7df5cf3c
-- title:
--   T15 L2 EP discriminant: T15: Exact L=2 Liouvillian discriminant identity:
-- statement:
--   T15: Exact L=2 Liouvillian discriminant identity:
--       (2*g - G)^2 - 64*Om^2 = 4*g^2 - 4*g*G + G^2 - 64*Om^2 (vanishing at the EP 8*Om = |2*g - G|).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCRNT.T15_L2_EP_discriminant` from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L226-L236

theorem QuantumCRNT.T15_L2_EP_discriminant (G Om g : Int) :
    (2 * g - G) * (2 * g - G) - 64 * (Om * Om) =
    4 * (g * g) - 4 * (g * G) + G * G - 64 * (Om * Om) := by sorry
