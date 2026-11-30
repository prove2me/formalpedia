-- Prove2me | Theorems.hex_bf.hex_ce.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_card_emb_887bc1f5aa9a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_card_emb_887bc1f5aa9a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:02.422397+00:00
-- url     : https://prove2.me/theorems/bfce243e-e287-552b-9242-acc66e0f0191
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows card emb 887bc1f5aa9a: P2 M Formalism Main Notions Bridge Lemma  rows card emb 887bc1f5aa9a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows card emb 887bc1f5aa9a construction uses the P2 M Formalism Main Notions Bridge Lemma  rows card emb 887bc1f5aa9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L593-L598
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L593-L598

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_card_emb_887bc1f5aa9a (D : D7) : Fintype.card (D.host.E →+* ℂ) = 2 * D.R.f := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_card_emb» := P2M_Formalism_MainNotions_BridgeLemma__rows_card_emb_887bc1f5aa9a
