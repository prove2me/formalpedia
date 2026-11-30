-- Prove2me | Theorems.hex_d4.hex_65.Thm_GlobalTheory_CompanionTheory_Chevalley_exists_common_root
-- name    : GlobalTheory.CompanionTheory.Chevalley.exists_common_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:49.491099+00:00
-- url     : https://prove2.me/theorems/d4652fde-e91c-4127-8bc7-33203ec4d768
-- title:
--   Chevalley: exists common root
-- statement:
--   The Chevalley construction uses the exists common root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L98-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L98-L118

import Mathlib
import Definitions.hex_88.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsValuationSubringExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Chevalley
variable {Ω L : Type*} [Field Ω] [Field L]

theorem GlobalTheory.CompanionTheory.Chevalley.exists_common_root [IsAlgClosed L] {k : Type*} [Field k] (ι : k →+* L) (I : Ideal k[X])
    (hI : I ≠ ⊤) : ∃ ξ : L, ∀ p ∈ I, eval₂ ι ξ p = 0 := by sorry
