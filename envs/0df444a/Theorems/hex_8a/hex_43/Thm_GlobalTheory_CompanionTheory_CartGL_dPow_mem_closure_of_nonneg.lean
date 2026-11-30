-- Prove2me | Theorems.hex_8a.hex_43.Thm_GlobalTheory_CompanionTheory_CartGL_dPow_mem_closure_of_nonneg
-- name    : GlobalTheory.CompanionTheory.CartGL.dPow_mem_closure_of_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T11:27:27.72672+00:00
-- url     : https://prove2.me/theorems/8a433510-2b53-4f46-9ea9-35c3dc781522
-- title:
--   Cart GL: d Pow mem closure of nonneg
-- statement:
--   The Cart GL construction uses the d Pow mem closure of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AntitonePowersInDominantMonoid.lean#L36-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AntitonePowersInDominantMonoid.lean#L36-L75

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

theorem GlobalTheory.CompanionTheory.CartGL.dPow_mem_closure_of_nonneg (p : Lˣ) (N : ℕ) :
    ∀ b : Fin n → ℤ, Antitone b → (∀ j, 0 ≤ b j) → (∀ j, b j ≤ N) →
      dPow p b ∈ Submonoid.closure (Set.range (tGen p : Fin (n + 2) → GL (Fin n) L)) := by sorry
