-- Prove2me | Theorems.hex_5e.hex_d3.Thm_P2M_Formalism_BasicNotions_Examples__gatTies_pos_base_a2eaaaaebf61
-- name    : P2M_Formalism_BasicNotions_Examples__gatTies_pos_base_a2eaaaaebf61
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:38:52.165246+00:00
-- url     : https://prove2.me/theorems/5ed39213-3ff2-4ffc-b1d4-282f37a6c4ec
-- title:
--   P2 M Formalism Basic Notions Examples  gat Ties pos base a2eaaaaebf61: P2 M Formalism Basic Notions Examples  gat Ties pos base a2eaaaaebf61
-- statement:
--   The P2 M Formalism Basic Notions Examples  gat Ties pos base a2eaaaaebf61 construction uses the P2 M Formalism Basic Notions Examples  gat Ties pos base a2eaaaaebf61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L321-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L321-L329

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0)
  (rOf : D.what₂.Word → ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))

theorem P2M_Formalism_BasicNotions_Examples__gatTies_pos_base_a2eaaaaebf61 (u) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (hT : Set.InjOn (fun x => (QuotientGroup.mk x : Quo (gPsi (H := D.host) (served_of h))))
      (bs u (D.what₂.places.resChar w)))
    {x : ↥(D.R.Psi)} (hx : x ∈ bs u (D.what₂.places.resChar w))
    (s : Fin (orderOf (gPsi (H := D.host) (served_of h)))) :
    D.eTau ((gatTies D h0 rOf bs).gat_pos u w h ⟨orbIdx (gPsi (served_of h)) x, s⟩) =
      x * gPsi (served_of h) ^ (s : ℕ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«gatTies_pos_base» := P2M_Formalism_BasicNotions_Examples__gatTies_pos_base_a2eaaaaebf61
