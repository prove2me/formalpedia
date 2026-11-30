-- Prove2me | Theorems.hex_99.hex_15.Thm_GlobalTheory_IsoTriv_LinChange_derivAt0_smulG
-- name    : GlobalTheory.IsoTriv.LinChange.derivAt0_smulG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:04.50021+00:00
-- url     : https://prove2.me/theorems/99157046-990b-53b6-b5c5-44eac19a071a
-- title:
--   Lin Change: deriv At0 smul G
-- statement:
--   The Lin Change construction uses the deriv At0 smul G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstCoeffOperatorLinearSubstitutionProof.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstCoeffOperatorLinearSubstitutionProof.lean#L55-L61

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

theorem GlobalTheory.IsoTriv.LinChange.derivAt0_smulG (b : K) (P : MvPolynomial σ K) (g : MvPowerSeries σ K) :
    derivAt0 P (b • g) = b * derivAt0 P g := by sorry
