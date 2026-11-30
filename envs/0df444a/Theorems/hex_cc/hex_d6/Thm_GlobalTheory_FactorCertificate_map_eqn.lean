-- Prove2me | Theorems.hex_cc.hex_d6.Thm_GlobalTheory_FactorCertificate_map_eqn
-- name    : GlobalTheory.FactorCertificate.map_eqn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:45:01.75554+00:00
-- url     : https://prove2.me/theorems/ccd614f5-51cb-4b25-8f22-94ad483e0042
-- title:
--   Factor Certificate: map eqn
-- statement:
--   The Factor Certificate construction uses the map eqn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSubringNoMonicFactorisationSpecialisation.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSubringNoMonicFactorisationSpecialisation.lean#L52-L59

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

theorem GlobalTheory.FactorCertificate.map_eqn {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (Ψ : R[X][X]) (a b m : ℕ)
    (p : ℕ × ℕ) :
    MvPolynomial.map f (eqn Ψ a b m p) = eqn (Ψ.map (mapRingHom f)) a b m p := by sorry
