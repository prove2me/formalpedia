-- Prove2me | Theorems.hex_99.hex_f0.Thm_P2M_Formalism_MainNotions_BridgeLemma__log_degree_bounds_1f52c7053500
-- name    : P2M_Formalism_MainNotions_BridgeLemma__log_degree_bounds_1f52c7053500
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:51.925568+00:00
-- url     : https://prove2.me/theorems/99f0f5c2-566b-5167-b883-0316c129113c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  log degree bounds 1f52c7053500: P2 M Formalism Main Notions Bridge Lemma  log degree bounds 1f52c7053500
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  log degree bounds 1f52c7053500 construction uses the P2 M Formalism Main Notions Bridge Lemma  log degree bounds 1f52c7053500 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L91-L109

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
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)

theorem P2M_Formalism_MainNotions_BridgeLemma__log_degree_bounds_1f52c7053500 {C' Cl Cg cb Cu cT CT C0 A : ℝ} (hH : Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A) :
    0 ≤ Real.logb 2 D.R.f ∧ Real.logb 2 D.R.f ≤ 3 / 2 * (A * (D.R.rS : ℝ) ^ 2) ∧
      cF D.R.f = 2 + Real.logb 2 D.R.f := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«log_degree_bounds» := P2M_Formalism_MainNotions_BridgeLemma__log_degree_bounds_1f52c7053500
