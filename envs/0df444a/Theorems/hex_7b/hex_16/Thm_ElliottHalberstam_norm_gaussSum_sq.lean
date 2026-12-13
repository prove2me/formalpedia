-- Prove2me | Theorems.hex_7b.hex_16.Thm_ElliottHalberstam_norm_gaussSum_sq
-- name    : ElliottHalberstam.norm_gaussSum_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:35:40.843002+00:00
-- url     : https://prove2.me/theorems/7b162b11-fdbb-5aa1-b803-0f2a9adafcc6
-- title:
--   |τ(χ)|² = q for a primitive character χ mod q
-- statement:
--   For a primitive Dirichlet character $\chi$ modulo $q$, the Gauss sum $\tau(\chi) = \sum_{a \bmod q} \chi(a)\, e(a/q)$ satisfies
--   $$|\tau(\chi)|^2 = q .$$
--
--   _Role:_ the normalisation that turns the additive large sieve into the large sieve for characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L158-L174

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_gaussSum_sq {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q := by sorry
