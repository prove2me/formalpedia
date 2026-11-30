-- Prove2me | Theorems.hex_ac.hex_ec.Thm_GlobalTheory_DirectedNoeth_mem_of_forall_mem_sup_pow
-- name    : GlobalTheory.DirectedNoeth.mem_of_forall_mem_sup_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:21.014955+00:00
-- url     : https://prove2.me/theorems/aceca1a0-ad2b-4649-8c7e-108e4e8a697e
-- title:
--   Directed Noeth: mem of forall mem sup pow
-- statement:
--   The Directed Noeth construction uses the mem of forall mem sup pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNoetherianRingOfDirectedPureUnion.lean#L10-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNoetherianRingOfDirectedPureUnion.lean#L10-L51

import Mathlib
import Definitions.hex_a0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsNoetherianRingOfIsAdicComplete
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNoetherianRingOfDirectedPureUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.DirectedNoeth
variable {S : Type} [CommRing S] [IsLocalRing S]

theorem GlobalTheory.DirectedNoeth.mem_of_forall_mem_sup_pow (T : Subring S) [IsNoetherianRing T]
    (hmax : ((maximalIdeal S).comap T.subtype).map T.subtype = maximalIdeal S)
    (hpure : ∀ J : Ideal T, (J.map T.subtype).comap T.subtype = J)
    (A : Ideal T) (x : T) (hx : ∀ n : ℕ, (x : S) ∈ A.map T.subtype ⊔ maximalIdeal S ^ n) :
    x ∈ A := by sorry
