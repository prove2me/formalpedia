-- Prove2me | Theorems.hex_ce.hex_87.Thm_Formalism_MainNotions_ColumnSystems_Pf_restSrcHalf_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restSrcHalf_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:53:48.325187+00:00
-- url     : https://prove2.me/theorems/ce87dfa9-1d42-5b26-9608-e261277f3d13
-- title:
--   Pf: rest Src Half of
-- statement:
--   The Pf construction uses the rest Src Half of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean#L96-L104

import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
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

theorem Formalism.MainNotions.ColumnSystems.Pf.restSrcHalf_of (h44 : BinomialRatioBeyondThreshold) (hP : PlaneAt) :
    TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc => ∃ Ct0 : ℝ, 0 < Ct0 ∧ ∀ Ct : ℝ, Ct0 ≤ Ct →
      SrcHalfAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by sorry
