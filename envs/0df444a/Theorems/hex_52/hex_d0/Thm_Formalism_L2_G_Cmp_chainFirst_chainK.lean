-- Prove2me | Theorems.hex_52.hex_d0.Thm_Formalism_L2_G_Cmp_chainFirst_chainK
-- name    : Formalism.L2.G.Cmp.chainFirst_chainK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:16:29.902967+00:00
-- url     : https://prove2.me/theorems/52d081fd-ad01-57a2-8235-3069c408f134
-- title:
--   Cmp: chain First chain K
-- statement:
--   The Cmp construction uses the chain First chain K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ChainFirstChainK.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ChainFirstChainK.lean#L88-L96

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

theorem Formalism.L2.G.Cmp.chainFirst_chainK (M : CmpMaps c Tw u w h Lv) (j : ℕ) (hj : j ≤ D.R.m)
    (x : ((Tw.fm u (D.what₂.muAt w)).lat 0).V) :
    (chainFirst M).chainK j (M.cmp 0 x) = M.cmp j (KLchain j x) := by sorry
