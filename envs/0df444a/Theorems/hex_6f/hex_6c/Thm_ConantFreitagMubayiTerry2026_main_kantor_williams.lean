-- Prove2me | Theorems.hex_6f.hex_6c.Thm_ConantFreitagMubayiTerry2026_main_kantor_williams
-- name    : ConantFreitagMubayiTerry2026.main_kantor_williams
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:30:55.716101+00:00
-- url     : https://prove2.me/theorems/6f6c534a-e025-59cb-9c91-a9c6ccdf4193
-- title:
--   Theorem 3.1: embedding in a Kantor-Williams plane with an explicit tower
-- statement:
--   A finite rich partial plane with n points and t incidences embeds in the affine plane coordinatized by a Kantor-Williams multiplication on a field F of characteristic 2, built from a strictly increasing chain of subfields K_1 < ... < K_t with |K_1| = 2, |K_{i+1}| = |K_i|^3 and |F| = |K_t|^(3^n).
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 3, Theorem thm:main2

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem main_kantor_williams {P : Type} [Finite P] (L : Set (Set P)) (hL : IsRich L) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2)
      (K : Fin (Nat.card (Incidences L)) → Subfield F) (ω : Fin (Nat.card (Incidences L)) → F),
      StrictMono K ∧
      (∀ h : 0 < Nat.card (Incidences L), Nat.card (K ⟨0, h⟩) = 2) ∧
      (∀ (i : Fin (Nat.card (Incidences L))) (h : i.val + 1 < Nat.card (Incidences L)),
        Nat.card (K ⟨i.val + 1, h⟩) = Nat.card (K i) ^ 3) ∧
      (∀ h : 0 < Nat.card (Incidences L),
        Nat.card F = Nat.card (K ⟨Nat.card (Incidences L) - 1, by omega⟩) ^ (3 ^ Nat.card P)) ∧
      Embeds L (affineLines F (kwMul K ω)) := by sorry

end ConantFreitagMubayiTerry2026
