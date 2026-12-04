-- Prove2me | Theorems.hex_bd.hex_df.Thm_P2M_GlobalTheory_PMon_lTensor_crisIncl_eq__V_fc5179ada9e0
-- name    : P2M_GlobalTheory_PMon_lTensor_crisIncl_eq__V_fc5179ada9e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:52:16.215292+00:00
-- url     : https://prove2.me/theorems/bddfaadc-5c85-5cf9-81e1-72cc935267cf
-- title:
--   P2 M Global Theory PMon l Tensor cris Incl eq  V fc5179ada9e0: P2 M Global Theory PMon l Tensor cris Incl eq  V fc5179ada9e0
-- statement:
--   The P2 M Global Theory PMon l Tensor cris Incl eq  V fc5179ada9e0 construction uses the P2 M Global Theory PMon l Tensor cris Incl eq  V fc5179ada9e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonodromyFrobeniusSolutionFil.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonodromyFrobeniusSolutionFil.lean#L13-L23

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_03.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystallineStatement
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisInclStatement
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTensorSemistablePeriodRingSurjectiveStatement
import Definitions.hex_3f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusTensorCrisToSemistableCommStatement
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyFrobeniusSolutionFil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem P2M_GlobalTheory_PMon_lTensor_crisIncl_eq__V_fc5179ada9e0 {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Bst P →ₐ[ℚ_[l]] P.R.BdR)
    (hι : ∀ b, ι (Polynomial.C b) = P.ιB b) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V]
    (w : V ⊗[ℚ_[l]] P.R.B) :
    LinearMap.lTensor V ι.toLinearMap (crisIncl P ℚ_[l] V w) = ιV (P.PD K) (LL := ℚ_[l]) (V := V) w := by sorry

alias «GlobalTheory».«PMon».«lTensor_crisIncl_eq_ιV» := P2M_GlobalTheory_PMon_lTensor_crisIncl_eq__V_fc5179ada9e0
