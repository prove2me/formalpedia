-- Prove2me | Theorems.hex_a9.hex_7e.Thm_Formalism_MainNotions_ColumnSystems_Pf_srcHalf_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.srcHalf_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:02.7399+00:00
-- url     : https://prove2.me/theorems/a97e979f-fdc2-5234-8feb-f2b6bf3d9c46
-- title:
--   Pf: src Half of
-- statement:
--   The Pf construction uses the src Half of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SrcHalf.lean#L36-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SrcHalf.lean#L36-L110

import Definitions.hex_0a.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinalTheorems
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_bc.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SrcHalf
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

theorem Formalism.MainNotions.ColumnSystems.Pf.srcHalf_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc H : ℝ} (hCm : 13 ≤ Cm) (hCt : 30 ≤ Ct)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (h44 : Lemma44At C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hM : MonoAt) (hP : PlaneAt) (hI : SymIntAt C0 CE1 CE2) :
    SrcHalfAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by sorry
