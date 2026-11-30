-- Prove2me | Theorems.hex_d1.hex_a1.Thm_Formalism_MainNotions_GramProductBounds_T_le_of_hyp
-- name    : Formalism.MainNotions.GramProductBounds.T_le_of_hyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:15.787624+00:00
-- url     : https://prove2.me/theorems/d1a18109-31df-5aad-8018-d1b3461cb020
-- title:
--   Gram Product Bounds: T le of hyp
-- statement:
--   The Gram Product Bounds construction uses the T le of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L20-L25

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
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
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.GramProductBounds.T_le_of_hyp {D : D7} {large₂ : SizeData₂ D} {u u' : D.what₂.Word} {C' Cl Cg cb Cu cT CT C0 A : ℝ}
    (hH : Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A) (w : D.what₂.Word) :
    ((Tu D w : ℕ) : ℝ) ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ)) := by sorry
