-- Prove2me | Theorems.hex_4d.hex_55.Thm_ProperDelayMajorization_Herm2_coupledMode_square_entries
-- name    : ProperDelayMajorization.Herm2.coupledMode_square_entries
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:13:03.934637+00:00
-- url     : https://prove2.me/theorems/4d559cdb-e5f9-56c2-85bf-083e2b0b4240
-- title:
--   Coupled Mode square entries
-- statement:
--   Exact projector scaling `Q_d² = 2 d · Q_d` for the complex coupled-mode generator `Q_d = [[d, i d], [-i d, d]]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProperDelayMajorization.Herm2.coupledMode_square_entries` from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L323-L345

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.Herm2.coupledMode_square_entries (d : Int) :
    let b : GInt := ⟨0, -d⟩
    let bc : GInt := b.conj
    (d * d + (GInt.mul bc b).re = 2 * d * d) ∧
    ((GInt.mul bc b).im = 0) ∧
    (GInt.add (GInt.scale d b) (GInt.scale d b) = GInt.scale (2 * d) b) := by sorry
