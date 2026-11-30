-- Prove2me | Theorems.hex_64.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__pow_le_gram_height_4de332da9f40
-- name    : P2M_Formalism_MainNotions_BridgeLemma__pow_le_gram_height_4de332da9f40
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:00:02.819298+00:00
-- url     : https://prove2.me/theorems/647d066a-b779-5ba4-80a9-42266c031a8b
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  pow le gram height 4de332da9f40: P2 M Formalism Main Notions Bridge Lemma  pow le gram height 4de332da9f40
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  pow le gram height 4de332da9f40 construction uses the P2 M Formalism Main Notions Bridge Lemma  pow le gram height 4de332da9f40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L44-L54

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

theorem P2M_Formalism_MainNotions_BridgeLemma__pow_le_gram_height_4de332da9f40 (C : ℝ) (Z : GramM D) :
    large₂.sc.b ^ (C ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) ≤ HHZ D large₂.sc.b C Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«pow_le_gram_height» := P2M_Formalism_MainNotions_BridgeLemma__pow_le_gram_height_4de332da9f40
