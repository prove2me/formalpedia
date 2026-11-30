-- Prove2me | Theorems.hex_5f.hex_c7.Thm_P2M_GlobalTheory_IsoTriv_LinChange_derivAt0_add__3822069df9b7
-- name    : P2M_GlobalTheory_IsoTriv_LinChange_derivAt0_add__3822069df9b7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:37:11.388605+00:00
-- url     : https://prove2.me/theorems/5fc7ec65-5eb2-4980-b8e0-ac737655d50a
-- title:
--   P2 M Global Theory Iso Triv Lin Change deriv At0 add  3822069df9b7: P2 M Global Theory Iso Triv Lin Change deriv At0 add  3822069df9b7
-- statement:
--   The P2 M Global Theory Iso Triv Lin Change deriv At0 add  3822069df9b7 construction uses the P2 M Global Theory Iso Triv Lin Change deriv At0 add  3822069df9b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstCoeffOperatorLinearSubstitutionProof.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstCoeffOperatorLinearSubstitutionProof.lean#L36-L45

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

theorem P2M_GlobalTheory_IsoTriv_LinChange_derivAt0_add__3822069df9b7 (P Q : MvPolynomial σ K) (g : MvPowerSeries σ K) :
    derivAt0 (P + Q) g = derivAt0 P g + derivAt0 Q g := by sorry

alias «GlobalTheory».«IsoTriv».«LinChange».«derivAt0_add'» := P2M_GlobalTheory_IsoTriv_LinChange_derivAt0_add__3822069df9b7
