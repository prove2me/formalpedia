-- Prove2me | Theorems.hex_5c.hex_ff.Thm_P2M_Formalism_MainNotions_BridgeLemma__scale_pow_le_gram_height_69c1b56b90a1
-- name    : P2M_Formalism_MainNotions_BridgeLemma__scale_pow_le_gram_height_69c1b56b90a1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:59:51.524926+00:00
-- url     : https://prove2.me/theorems/5cff273a-5205-5765-9cf1-d863858e52cb
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  scale pow le gram height 69c1b56b90a1: P2 M Formalism Main Notions Bridge Lemma  scale pow le gram height 69c1b56b90a1
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  scale pow le gram height 69c1b56b90a1 construction uses the P2 M Formalism Main Notions Bridge Lemma  scale pow le gram height 69c1b56b90a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L68-L76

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

theorem P2M_Formalism_MainNotions_BridgeLemma__scale_pow_le_gram_height_69c1b56b90a1 {C K : ℝ} (hK : K ≤ C ^ 2) (Z : GramM D) :
    large₂.sc.b ^ (K * (D.R.m : ℝ) * D.R.f) ≤ HHZ D large₂.sc.b C Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«scale_pow_le_gram_height» := P2M_Formalism_MainNotions_BridgeLemma__scale_pow_le_gram_height_69c1b56b90a1
