-- Prove2me | Theorems.hex_bb.hex_bc.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_m_alt_5eb48a47d648
-- name    : P2M_Formalism_MainNotions_BridgeLemma__one_le_m_alt_5eb48a47d648
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:00:03.540116+00:00
-- url     : https://prove2.me/theorems/bbbcb39f-ac00-5674-b51f-2afd2dc9bde7
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  one le m alt 5eb48a47d648: P2 M Formalism Main Notions Bridge Lemma  one le m alt 5eb48a47d648
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  one le m alt 5eb48a47d648 construction uses the P2 M Formalism Main Notions Bridge Lemma  one le m alt 5eb48a47d648 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L60-L62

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

theorem P2M_Formalism_MainNotions_BridgeLemma__one_le_m_alt_5eb48a47d648 : (1 : ℝ) ≤ D.R.m := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«one_le_m_alt» := P2M_Formalism_MainNotions_BridgeLemma__one_le_m_alt_5eb48a47d648
