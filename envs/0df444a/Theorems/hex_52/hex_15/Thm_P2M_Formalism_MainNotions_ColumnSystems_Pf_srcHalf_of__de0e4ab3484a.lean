-- Prove2me | Theorems.hex_52.hex_15.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_srcHalf_of__de0e4ab3484a
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_srcHalf_of__de0e4ab3484a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:19.490006+00:00
-- url     : https://prove2.me/theorems/52154345-f605-566e-b3a3-bb19eb285e58
-- title:
--   P2 M Formalism Main Notions Column Systems Pf src Half of  de0e4ab3484a: P2 M Formalism Main Notions Column Systems Pf src Half of  de0e4ab3484a
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf src Half of  de0e4ab3484a construction uses the P2 M Formalism Main Notions Column Systems Pf src Half of  de0e4ab3484a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean#L90-L94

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

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_srcHalf_of__de0e4ab3484a {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc H : ℝ} (hCm : 13 ≤ Cm) (hCt : 30 ≤ Ct)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (h44 : Lemma44At C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hP : PlaneAt) :
    SrcHalfAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«srcHalf_of'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_srcHalf_of__de0e4ab3484a
