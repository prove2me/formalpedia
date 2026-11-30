-- Prove2me | Theorems.hex_ce.hex_5a.Thm_GlobalTheory_CompanionTheory_Chevalley_isLocalRing_of_maximal
-- name    : GlobalTheory.CompanionTheory.Chevalley.isLocalRing_of_maximal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:00.901106+00:00
-- url     : https://prove2.me/theorems/ce5a90c2-8416-407a-8a94-170df19fd51e
-- title:
--   Chevalley: is Local Ring of maximal
-- statement:
--   The Chevalley construction uses the is Local Ring of maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L79-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L79-L96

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

theorem GlobalTheory.CompanionTheory.Chevalley.isLocalRing_of_maximal {G : Subring (Ω × L)} (hG : Maximal Functional G) :
    IsLocalRing G := by sorry
