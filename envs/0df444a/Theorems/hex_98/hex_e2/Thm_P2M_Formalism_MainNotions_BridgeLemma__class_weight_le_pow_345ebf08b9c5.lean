-- Prove2me | Theorems.hex_98.hex_e2.Thm_P2M_Formalism_MainNotions_BridgeLemma__class_weight_le_pow_345ebf08b9c5
-- name    : P2M_Formalism_MainNotions_BridgeLemma__class_weight_le_pow_345ebf08b9c5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:47.3349+00:00
-- url     : https://prove2.me/theorems/98e2b843-e7ad-53f7-95f3-3ecb8c9af2ad
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  class weight le pow 345ebf08b9c5: P2 M Formalism Main Notions Bridge Lemma  class weight le pow 345ebf08b9c5
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  class weight le pow 345ebf08b9c5 construction uses the P2 M Formalism Main Notions Bridge Lemma  class weight le pow 345ebf08b9c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L230-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L230-L315

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)

theorem P2M_Formalism_MainNotions_BridgeLemma__class_weight_le_pow_345ebf08b9c5 {C' Cl Cg cb Cu cT CT C0 : ℝ} (h : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hCl : 1 ≤ Cl) :
    classWeightAlt D * 9 ^ D.R.f ≤ large₂.sc.b ^ ((10 + |Cg|) * (D.R.m : ℝ) * D.R.f) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«class_weight_le_pow» := P2M_Formalism_MainNotions_BridgeLemma__class_weight_le_pow_345ebf08b9c5
