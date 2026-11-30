-- Prove2me | Theorems.hex_4d.hex_6e.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_size_generic_d3f0b61e15bf
-- name    : P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_size_generic_d3f0b61e15bf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:59:52.838311+00:00
-- url     : https://prove2.me/theorems/4d6ee14d-27be-5f83-b803-41d666eb9ceb
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  one le gram size generic d3f0b61e15bf: P2 M Formalism Main Notions Bridge Lemma  one le gram size generic d3f0b61e15bf
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  one le gram size generic d3f0b61e15bf construction uses the P2 M Formalism Main Notions Bridge Lemma  one le gram size generic d3f0b61e15bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L34-L42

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

theorem P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_size_generic_d3f0b61e15bf (C : ℝ) (Z : GramM D) : 1 ≤ sizeZ D large₂.sc.b C Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«one_le_gram_size_generic» := P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_size_generic_d3f0b61e15bf
