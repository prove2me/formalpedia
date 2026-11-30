-- Prove2me | Theorems.hex_d1.hex_ca.Thm_GlobalTheory_IsoTriv_LinChange_mfact_add_single
-- name    : GlobalTheory.IsoTriv.LinChange.mfact_add_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:03.099899+00:00
-- url     : https://prove2.me/theorems/d1ca6853-fbfb-586f-ba76-a7a4d4fd72d0
-- title:
--   Lin Change: mfact add single
-- statement:
--   The Lin Change construction uses the mfact add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstCoeffOperatorLinearSubstitutionProof.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstCoeffOperatorLinearSubstitutionProof.lean#L24-L34

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_46.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstCoeffOperatorLinearSubstitutionProof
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
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.LinChange
open MvPowerSeries GlobalTheory.FGDepth
variable {K : Type} [Field K] {σ : Type}

theorem GlobalTheory.IsoTriv.LinChange.mfact_add_single [Fintype σ] [DecidableEq σ] (α : σ →₀ ℕ) (l : σ) :
    (mfact (α + Finsupp.single l 1) : K) = mfact α * ((α l : K) + 1) := by sorry
