-- Prove2me | Theorems.hex_65.hex_92.Thm_Formalism_L2_G_Cmp_kernelAtPrime_comparisonMaps_integral
-- name    : Formalism.L2.G.Cmp.kernelAtPrime_comparisonMaps_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:25.271922+00:00
-- url     : https://prove2.me/theorems/6592107f-fda9-58ac-a04e-0d4630d0a0e4
-- title:
--   Cmp: kernel At Prime comparison Maps integral
-- statement:
--   The Cmp construction uses the kernel At Prime comparison Maps integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ComparisonZeroEmbedding.lean#L158-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ComparisonZeroEmbedding.lean#L158-L164

import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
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

theorem Formalism.L2.G.Cmp.kernelAtPrime_comparisonMaps_integral {D : D7} (Gt : GatTies D) {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
    [Fact (D.what₂.places.resChar w).Prime]
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
    (K : KerData D c Tw u w h Lv) : (kerAtP_of Gt K).CmpIntAll := by sorry
