-- Prove2me | Theorems.hex_95.hex_7a.Thm_GlobalTheory_CompanionTheory_Chevalley_inv_mem
-- name    : GlobalTheory.CompanionTheory.Chevalley.inv_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:12.376893+00:00
-- url     : https://prove2.me/theorems/957a89cd-8211-4a3c-9503-f51a7d16f1bd
-- title:
--   Chevalley: inv mem
-- statement:
--   The Chevalley construction uses the inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L44-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L44-L60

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

theorem GlobalTheory.CompanionTheory.Chevalley.inv_mem {G : Subring (Ω × L)} (hG : Maximal Functional G) {b : Ω} {l : L}
    (hb : (b, l) ∈ G) (hl : l ≠ 0) : (b⁻¹, l⁻¹) ∈ G := by sorry
