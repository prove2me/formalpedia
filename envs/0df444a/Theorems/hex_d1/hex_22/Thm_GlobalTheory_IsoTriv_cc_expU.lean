-- Prove2me | Theorems.hex_d1.hex_22.Thm_GlobalTheory_IsoTriv_cc_expU
-- name    : GlobalTheory.IsoTriv.cc_expU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:25:45.674699+00:00
-- url     : https://prove2.me/theorems/d1225576-8b23-5700-8be1-f617eeffef9d
-- title:
--   Iso Triv: cc exp U
-- statement:
--   The Iso Triv construction uses the cc exp U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIntegralUnitsSubgroupExpHomProof.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIntegralUnitsSubgroupExpHomProof.lean#L34-L39

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8a.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtCoeffSingleSubst
import Definitions.hex_e3.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIntegralUnitsSubgroupExpHomProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv
open MvPowerSeries ReciprocityTheory.PGsh
variable {C : Type} [Field C] [CharZero C] {σ : Type}

theorem GlobalTheory.IsoTriv.cc_expU (s : MvPowerSeries σ C) (hs : constantCoeff s = 0) :
    constantCoeff (PowerSeries.subst s (PowerSeries.exp C)) = 1 := by sorry
