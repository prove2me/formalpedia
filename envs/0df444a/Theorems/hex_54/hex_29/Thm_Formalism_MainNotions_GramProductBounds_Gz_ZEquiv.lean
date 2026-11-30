-- Prove2me | Theorems.hex_54.hex_29.Thm_Formalism_MainNotions_GramProductBounds_Gz_ZEquiv
-- name    : Formalism.MainNotions.GramProductBounds.Gz_ZEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:08.7573+00:00
-- url     : https://prove2.me/theorems/54299dda-2c1b-53a1-8e94-5be42c8c8bfb
-- title:
--   Gram Product Bounds: Gz ZEquiv
-- statement:
--   The Gram Product Bounds construction uses the Gz ZEquiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductBounds.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductBounds.lean#L82-L85

import Definitions.hex_6a.hex_c0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InertPrimesSquareNormOfGeneral
import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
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

theorem Formalism.MainNotions.GramProductBounds.Gz_ZEquiv {Z Z₂ : GramM D} (h : ZEquiv Z Z₂) (T T' : ℝ) (τ : D.what₂.Tau) :
    Cnt.Gz D T T' Z₂ τ = Cnt.Gz D T T' Z τ := by sorry
