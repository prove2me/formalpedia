-- Prove2me | Theorems.hex_d6.hex_c6.Thm_Formalism_MainNotions_GramProductBounds_absDl_nonneg
-- name    : Formalism.MainNotions.GramProductBounds.absDl_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:15:45.390514+00:00
-- url     : https://prove2.me/theorems/d6c642cd-0eb2-5e2e-80e9-a0ab49f72630
-- title:
--   Gram Product Bounds: abs Dl nonneg
-- statement:
--   The Gram Product Bounds construction uses the abs Dl nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBound.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBound.lean#L26-L30

import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
import Definitions.hex_37.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBound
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)

theorem Formalism.MainNotions.GramProductBounds.absDl_nonneg (Z : GramM D) (l : ℕ) (τ : D.what₂.Tau) : 0 ≤ Cnt.absDl D Z l τ := by sorry
