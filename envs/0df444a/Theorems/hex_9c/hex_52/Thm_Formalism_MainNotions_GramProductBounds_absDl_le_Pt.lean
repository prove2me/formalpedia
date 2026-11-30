-- Prove2me | Theorems.hex_9c.hex_52.Thm_Formalism_MainNotions_GramProductBounds_absDl_le_Pt
-- name    : Formalism.MainNotions.GramProductBounds.absDl_le_Pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:36:02.751301+00:00
-- url     : https://prove2.me/theorems/9c528923-6ed7-534c-bcef-ea20452e893f
-- title:
--   Gram Product Bounds: abs Dl le Pt
-- statement:
--   The Gram Product Bounds construction uses the abs Dl le Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L36-L45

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
variable (D : D7) (u u' : D.what₂.Word)

theorem Formalism.MainNotions.GramProductBounds.absDl_le_Pt {b C : ℝ} (hb : 0 < b) (Z : GramM D) (τ : D.what₂.Tau) {l : ℕ}
    (hl : l ∈ Finset.Icc 1 (D.R.rS + 1)) :
    Cnt.absDl D Z l τ ≤ b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ := by sorry
