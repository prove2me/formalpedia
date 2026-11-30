-- Prove2me | Theorems.hex_c5.hex_b5.Thm_P2M_Formalism_BasicNotions_LocalToGlobal__cmp_KL_61ca5d3c4fcd
-- name    : P2M_Formalism_BasicNotions_LocalToGlobal__cmp_KL_61ca5d3c4fcd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:57:09.947338+00:00
-- url     : https://prove2.me/theorems/c5b598b3-7ef2-4220-a908-92f5151bd099
-- title:
--   P2 M Formalism Basic Notions Local To Global  cmp KL 61ca5d3c4fcd: P2 M Formalism Basic Notions Local To Global  cmp KL 61ca5d3c4fcd
-- statement:
--   The P2 M Formalism Basic Notions Local To Global  cmp KL 61ca5d3c4fcd construction uses the P2 M Formalism Basic Notions Local To Global  cmp KL 61ca5d3c4fcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKerP.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKerP.lean#L76-L82

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G NumberField
noncomputable section
open Formalism Formalism.BasicNotions

theorem P2M_Formalism_BasicNotions_LocalToGlobal__cmp_KL_61ca5d3c4fcd {D : D7} {Gt : GatTies D} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word}
    {w : D.what₂.places.Pl} [Fact (D.what₂.places.resChar w).Prime]
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
    {Ch : Chain Lv} (Kp : LocalToGlobal₂ D Gt c Tw u w h Ch) (j : ℕ) (hj : j < D.R.m)
    (hK : (Tw.fm u (D.what₂.muAt w)).KRat j) (x : ((Tw.fm u (D.what₂.muAt w)).lat j).V) :
    Kp.cmp (j + 1) ((Tw.fm u (D.what₂.muAt w)).KL j hK x) = Ch.Kz j (Kp.cmp j x) := by sorry

alias «Formalism».«BasicNotions».«LocalToGlobal₂».«cmp_KL» := P2M_Formalism_BasicNotions_LocalToGlobal__cmp_KL_61ca5d3c4fcd
