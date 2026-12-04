-- Prove2me | Theorems.hex_d0.hex_eb.Thm_P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness__D_smulA_268db82339de
-- name    : P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness__D_smulA_268db82339de
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:50:44.943748+00:00
-- url     : https://prove2.me/theorems/d0eb6c1f-470c-5df9-989d-c6f658363f15
-- title:
--   P2 M Global Theory NL Frobenius Matrix Uniqueness  D smul A 268db82339de: P2 M Global Theory NL Frobenius Matrix Uniqueness  D smul A 268db82339de
-- statement:
--   The P2 M Global Theory NL Frobenius Matrix Uniqueness  D smul A 268db82339de construction uses the P2 M Global Theory NL Frobenius Matrix Uniqueness  D smul A 268db82339de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L71-L74

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
import Theorems.hex_eb.hex_32.Thm_P2M_GlobalTheory_NL_InvX__D_smulA_0bc98b081434
import Theorems.hex_95.hex_cc.Thm_P2M_GlobalTheory_Sandwich__D_smulA_af58782e419e
import Theorems.hex_f9.hex_75.Thm_P2M_GlobalTheory_TorsionBoundCompare__D_smulA_89a943bc94b3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobeniusMatrixUniqueness
open Formalism.MainNotions.DeltaInvariantLattices
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness__D_smulA_268db82339de (a : LetA O n) (x : W.DD T) : W.φD T (a • x) = W.φA a • W.φD T x := by sorry

alias «GlobalTheory».«NL».«FrobeniusMatrixUniqueness».«φD_smulA» := P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness__D_smulA_268db82339de
