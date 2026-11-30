-- Prove2me | Theorems.hex_c3.hex_ec.Thm_GlobalTheory_CompanionTheory_CartGL_exists_tExp_eq_indicator
-- name    : GlobalTheory.CompanionTheory.CartGL.exists_tExp_eq_indicator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T11:27:15.002503+00:00
-- url     : https://prove2.me/theorems/c3ec8dbe-67e3-4eb0-9ed5-13c22717e03f
-- title:
--   Cart GL: exists t Exp eq indicator
-- statement:
--   The Cart GL construction uses the exists t Exp eq indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AntitonePowersInDominantMonoid.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AntitonePowersInDominantMonoid.lean#L10-L34

import Mathlib
import Definitions.hex_32.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EntryMulSubOne
import Definitions.hex_f7.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AntitonePowersInDominantMonoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CartGL
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CartGL.exists_tExp_eq_indicator (b : Fin n → ℤ) (hb : Antitone b) :
    ∃ i : Fin (n + 2), tExp n i = fun j => if 0 < b j then 1 else 0 := by sorry
