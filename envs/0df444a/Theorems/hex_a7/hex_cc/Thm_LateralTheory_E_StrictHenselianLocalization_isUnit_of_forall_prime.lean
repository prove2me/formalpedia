-- Prove2me | Theorems.hex_a7.hex_cc.Thm_LateralTheory_E_StrictHenselianLocalization_isUnit_of_forall_prime
-- name    : LateralTheory.E.StrictHenselianLocalization.isUnit_of_forall_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:06:58.912937+00:00
-- url     : https://prove2.me/theorems/a7ccca20-90c6-5f78-a0d4-77a8c924960d
-- title:
--   Strict Henselian Localization: is Unit of forall prime
-- statement:
--   The Strict Henselian Localization construction uses the is Unit of forall prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselianLocalization.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselianLocalization.lean#L9-L13

import Definitions.hex_fe.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSys
import Definitions.hex_2d.hex_f3.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselianLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf LateralTheory.E.LeafInj0VPf LateralTheory.E.LeafSHPtPf
open LateralTheory LateralTheory.E LateralTheory.E.StrictHenselianLocalization
open LateralTheory.E.StrictHenselianNeighbourhood

theorem LateralTheory.E.StrictHenselianLocalization.isUnit_of_forall_prime {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (y : R)
    (h : ∀ p : PrimeSpectrum S, ψ y ∉ p.asIdeal) : IsUnit (ψ y) := by sorry
