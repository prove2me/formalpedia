-- Prove2me | Theorems.hex_97.hex_5e.Thm_ApollonianDescartesCaseyGeometry_apollonian_fundamental_mod12_mod24_obstruction
-- name    : ApollonianDescartesCaseyGeometry.apollonian_fundamental_mod12_mod24_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:06.611093+00:00
-- url     : https://prove2.me/theorems/975e71e9-f403-5e4a-802d-c612e4af0242
-- title:
--   Apollonian fundamental mod12 mod24 obstruction: **Theorem 5** (`apollonian_fundamental_mod12_mod24_obstruction`):
-- statement:
--   **Theorem 5** (`apollonian_fundamental_mod12_mod24_obstruction`):
--       Exact parity and closed mod-12 / mod-24 congruence obstruction for the fundamental integral
--       Apollonian gasket `(-1, 2, 2, 3)`:
--       (i) Any integer solution of `Q₂(a,b,c,d) = 0` has even sum `(a + b + c + d) % 2 = 0`;
--       (ii) `isApollonianFundState (-1) 2 2 3` holds;
--       (iii) `isApollonianFundState` is closed under all four Apollonian generators `S₁, S₂, S₃, S₄`;
--       (iv) Every bend `x` in any state satisfying `isApollonianFundState` obeys
--            `x % 12 ∈ {2, 3, 6, 11}` (and hence `x % 24 ∈ {2, 3, 6, 11, 14, 15, 18, 23}`),
--            unconditionally ruling out 8 of 12 residue classes mod 12 (16 of 24 mod 24).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.apollonian_fundamental_mod12_mod24_obstruction` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L185-L272

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.apollonian_fundamental_mod12_mod24_obstruction (a b c d : Int) :
    (descartesQ2 a b c d = 0 → (a + b + c + d) % 2 = 0) ∧
    isApollonianFundState (-1) 2 2 3 ∧
    (isApollonianFundState a b c d →
      isApollonianFundState (2 * (b + c + d) - a) b c d ∧
      isApollonianFundState a (2 * (a + c + d) - b) c d ∧
      isApollonianFundState a b (2 * (a + b + d) - c) d ∧
      isApollonianFundState a b c (2 * (a + b + c) - d) ∧
      (a % 12 = 2 ∨ a % 12 = 3 ∨ a % 12 = 6 ∨ a % 12 = 11) ∧
      (b % 12 = 2 ∨ b % 12 = 3 ∨ b % 12 = 6 ∨ b % 12 = 11) ∧
      (c % 12 = 2 ∨ c % 12 = 3 ∨ c % 12 = 6 ∨ c % 12 = 11) ∧
      (d % 12 = 2 ∨ d % 12 = 3 ∨ d % 12 = 6 ∨ d % 12 = 11)) := by sorry
