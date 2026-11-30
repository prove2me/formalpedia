-- Prove2me | Theorems.hex_ae.hex_94.Thm_GlobalTheory_FactorCertificate_map_monicOf
-- name    : GlobalTheory.FactorCertificate.map_monicOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:44:59.573861+00:00
-- url     : https://prove2.me/theorems/ae94e67a-586b-58ac-8e0a-da4d44185d58
-- title:
--   Factor Certificate: map monic Of
-- statement:
--   The Factor Certificate construction uses the map monic Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSubringNoMonicFactorisationSpecialisation.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSubringNoMonicFactorisationSpecialisation.lean#L12-L15

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate

theorem GlobalTheory.FactorCertificate.map_monicOf {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d m : ℕ}
    (v : Fin d × Fin (m + 1) → R) :
    (monicOf v).map (mapRingHom f) = monicOf (fun x => f (v x)) := by sorry
