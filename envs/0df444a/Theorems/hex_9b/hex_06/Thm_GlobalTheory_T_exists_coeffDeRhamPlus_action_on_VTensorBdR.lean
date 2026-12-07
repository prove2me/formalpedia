-- Prove2me | Theorems.hex_9b.hex_06.Thm_GlobalTheory_T_exists_coeffDeRhamPlus_action_on_VTensorBdR
-- name    : GlobalTheory.T.exists_coeffDeRhamPlus_action_on_VTensorBdR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:14.553652+00:00
-- url     : https://prove2.me/theorems/9b06fa2f-0224-5a6f-a445-268ba341a45a
-- title:
--   T: exists coeff De Rham Plus action on VTensor Bd R
-- statement:
--   The T construction uses the exists coeff De Rham Plus action on VTensor Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffDeRhamPlusActionOnVTensorBdRStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffDeRhamPlusActionOnVTensorBdRStatement.lean#L8-L9

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffDeRhamPlusActionOnVTensorBdR
import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_8b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffDeRhamPlusActionOnVTensorBdRStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coeffDeRhamPlus_action_on_VTensorBdR : ∀ (l : ℕ) [Fact l.Prime] (Pl : LocPrime l) (AI : LocAinf l Pl) (Td : LocTied l Pl AI) (LL : FinExt l) (T : QLat LL), ∃ A : OD l ↥(OL LL) →+ (T.V ⊗[ℚ_[l]] Pl.R.BdR →+ T.V ⊗[ℚ_[l]] Pl.R.BdR), ∀ (o : ↥(OL LL)) (b : Per.BdRp l) (v : T.V) (c : Pl.R.BdR), A (o ⊗ₜ[ℤ_[l]] b) (v ⊗ₜ[ℚ_[l]] c) = ((o : ↥LL.1) • v) ⊗ₜ[ℚ_[l]] (GlobalTheory.BKGal.JumpDR.cD Td b * c) := by sorry
