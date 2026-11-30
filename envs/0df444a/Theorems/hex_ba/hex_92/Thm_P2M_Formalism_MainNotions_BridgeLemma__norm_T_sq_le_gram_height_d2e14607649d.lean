-- Prove2me | Theorems.hex_ba.hex_92.Thm_P2M_Formalism_MainNotions_BridgeLemma__norm_T_sq_le_gram_height_d2e14607649d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__norm_T_sq_le_gram_height_d2e14607649d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:10.125412+00:00
-- url     : https://prove2.me/theorems/ba928a13-f34a-5db6-aba0-c3c6c3f19846
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  norm T sq le gram height d2e14607649d: P2 M Formalism Main Notions Bridge Lemma  norm T sq le gram height d2e14607649d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  norm T sq le gram height d2e14607649d construction uses the P2 M Formalism Main Notions Bridge Lemma  norm T sq le gram height d2e14607649d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L89-L97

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

theorem P2M_Formalism_MainNotions_BridgeLemma__norm_T_sq_le_gram_height_d2e14607649d {C' Cl Cg cb Cu cT CT C0 C : ℝ} (h : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (u : D.what₂.Word)
    (hCT : 2 * CT ≤ C ^ 2) (Z : GramM D) : NT D u ^ 2 ≤ HHZ D large₂.sc.b C Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«norm_T_sq_le_gram_height» := P2M_Formalism_MainNotions_BridgeLemma__norm_T_sq_le_gram_height_d2e14607649d
