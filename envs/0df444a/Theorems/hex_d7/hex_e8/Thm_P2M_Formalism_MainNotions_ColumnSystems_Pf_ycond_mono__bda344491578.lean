-- Prove2me | Theorems.hex_d7.hex_e8.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_ycond_mono__bda344491578
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_ycond_mono__bda344491578
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:59.61014+00:00
-- url     : https://prove2.me/theorems/d7e8a771-1911-509a-b2f4-93daf462a9fa
-- title:
--   P2 M Formalism Main Notions Column Systems Pf ycond mono  bda344491578: P2 M Formalism Main Notions Column Systems Pf ycond mono  bda344491578
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf ycond mono  bda344491578 construction uses the P2 M Formalism Main Notions Column Systems Pf ycond mono  bda344491578 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/MapFloorMono.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/MapFloorMono.lean#L9-L17

import Definitions.hex_bc.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SrcHalf
import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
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

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_ycond_mono__bda344491578 {K : Type*} [CommRing K] {N r : ℕ} [NeZero r] (LL : ChainLetters N) (j : ℕ) {M M' : WithTop ℤ}
    (h : M' ≤ M) : YCond K (r := r) LL j M' ≤ YCond K (r := r) LL j M := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«ycond_mono'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_ycond_mono__bda344491578
