-- Prove2me | Theorems.hex_c5.hex_93.Thm_P2M_GlobalTheory_T_isNoetherianRing_of_directed_pure_union__96f3972d3b53
-- name    : P2M_GlobalTheory_T_isNoetherianRing_of_directed_pure_union__96f3972d3b53
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:56:18.306164+00:00
-- url     : https://prove2.me/theorems/c5939321-ec7e-4239-ad2f-8f405c0cfd72
-- title:
--   P2 M Global Theory T is Noetherian Ring of directed pure union  96f3972d3b53: P2 M Global Theory T is Noetherian Ring of directed pure union  96f3972d3b53
-- statement:
--   The P2 M Global Theory T is Noetherian Ring of directed pure union  96f3972d3b53 construction uses the P2 M Global Theory T is Noetherian Ring of directed pure union  96f3972d3b53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNoetherianRingOfDirectedPureUnionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNoetherianRingOfDirectedPureUnionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNoetherianRingOfDirectedPureUnion
import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNoetherianRingOfDirectedPureUnionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isNoetherianRing_of_directed_pure_union__96f3972d3b53 : ∀ (S : Type) [CommRing S] [IsLocalRing S] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (R : ι → Subring S), Monotone R → (∀ x : S, ∃ i, x ∈ R i) → (∀ i, IsNoetherianRing (R i)) → (∀ i, ((maximalIdeal S).comap (R i).subtype).map (R i).subtype = maximalIdeal S) → (∀ i (J : Ideal (R i)), (J.map (R i).subtype).comap (R i).subtype = J) → IsNoetherianRing S := by sorry

alias «GlobalTheory».«T».«isNoetherianRing_of_directed_pure_union'» := P2M_GlobalTheory_T_isNoetherianRing_of_directed_pure_union__96f3972d3b53
