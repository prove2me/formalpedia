-- Prove2me | Theorems.hex_a1.hex_75.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_scale_c45d001b3546
-- name    : P2M_Formalism_MainNotions_BridgeLemma__one_le_scale_c45d001b3546
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:24:05.882286+00:00
-- url     : https://prove2.me/theorems/a17509ce-9e11-47ad-a475-f81ace3b65fc
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  one le scale c45d001b3546: P2 M Formalism Main Notions Bridge Lemma  one le scale c45d001b3546
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  one le scale c45d001b3546 construction uses the P2 M Formalism Main Notions Bridge Lemma  one le scale c45d001b3546 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L32-L32

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)

theorem P2M_Formalism_MainNotions_BridgeLemma__one_le_scale_c45d001b3546 : (1 : ℝ) ≤ large₂.sc.b := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«one_le_scale» := P2M_Formalism_MainNotions_BridgeLemma__one_le_scale_c45d001b3546
