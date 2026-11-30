-- Prove2me | Theorems.hex_75.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_symVar_inl_fst
-- name    : Formalism.MainNotions.ColumnSystems.Pf.symVar_inl_fst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:17:42.50512+00:00
-- url     : https://prove2.me/theorems/755e93d3-9275-4ed8-954b-ac1aa578fd76
-- title:
--   Pf: sym Var inl fst
-- statement:
--   The Pf construction uses the sym Var inl fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L272-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L272-L275

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.symVar_inl_fst (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (a : Fin (2 * segS X.TT j + 1 + 1))
    (c : Fin X.m) : (symVar C0 CE1 CE2 X j (Sum.inl (a, c))).1 = letterOf X j a := by sorry
