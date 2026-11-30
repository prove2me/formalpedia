-- Prove2me | Theorems.hex_61.hex_3a.Thm_Formalism_L2_G_Cmp_chainFirst_unique
-- name    : Formalism.L2.G.Cmp.chainFirst_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:02:05.274577+00:00
-- url     : https://prove2.me/theorems/613ac6a1-20d5-4aca-a004-6d60325cceea
-- title:
--   Cmp: chain First unique
-- statement:
--   The Cmp construction uses the chain First unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ChainFirstChainK.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ChainFirstChainK.lean#L73-L82

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0f.hex_b5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsComplRatCompl
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u w h Lv}

theorem Formalism.L2.G.Cmp.chainFirst_unique (M : CmpMaps c Tw u w h Lv) (Ch : Chain Lv) (j : ℕ) (hj : j < D.R.m)
    (hK : (Tw.fm u (D.what₂.muAt w)).KRat j)
    (hC : ∀ (x : ((Tw.fm u (D.what₂.muAt w)).lat j).V) (y : ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V),
      (Tw.fm u (D.what₂.muAt w)).emb (j + 1) y = (D.chTw u (D.what₂.muAt w)).K j ((Tw.fm u (D.what₂.muAt w)).emb j x) →
      M.cmp (j + 1) y = Ch.Kz j (M.cmp j x))
    (F : Lv.Fm j) (hF : F ∈ spanK (M.cmp j)) : Ch.Kz j F = (chainFirst M).Kz j F := by sorry
