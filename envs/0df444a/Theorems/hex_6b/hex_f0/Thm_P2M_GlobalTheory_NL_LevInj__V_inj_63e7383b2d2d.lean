-- Prove2me | Theorems.hex_6b.hex_f0.Thm_P2M_GlobalTheory_NL_LevInj__V_inj_63e7383b2d2d
-- name    : P2M_GlobalTheory_NL_LevInj__V_inj_63e7383b2d2d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:40.111086+00:00
-- url     : https://prove2.me/theorems/6bf017bc-bd3b-5f14-880a-e59fd3ffb575
-- title:
--   P2 M Global Theory NL Lev Inj  V inj 63e7383b2d2d: P2 M Global Theory NL Lev Inj  V inj 63e7383b2d2d
-- statement:
--   The P2 M Global Theory NL Lev Inj  V inj 63e7383b2d2d construction uses the P2 M Global Theory NL Lev Inj  V inj 63e7383b2d2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionBasisDivisibility.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionBasisDivisibility.lean#L235-L237

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LevInj
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_GlobalTheory_NL_LevInj__V_inj_63e7383b2d2d {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V] :
    Function.Injective (ιV PD (LL := LL) (V := V)) := by sorry

alias «GlobalTheory».«NL».«LevInj».«ιV_inj» := P2M_GlobalTheory_NL_LevInj__V_inj_63e7383b2d2d
