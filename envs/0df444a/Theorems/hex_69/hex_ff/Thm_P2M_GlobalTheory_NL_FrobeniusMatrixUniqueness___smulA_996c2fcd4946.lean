-- Prove2me | Theorems.hex_69.hex_ff.Thm_P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness___smulA_996c2fcd4946
-- name    : P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness___smulA_996c2fcd4946
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:50:42.895137+00:00
-- url     : https://prove2.me/theorems/69ffd8e3-9919-585d-9f77-30e3a8adaff2
-- title:
--   P2 M Global Theory NL Frobenius Matrix Uniqueness   smul A 996c2fcd4946: P2 M Global Theory NL Frobenius Matrix Uniqueness   smul A 996c2fcd4946
-- statement:
--   The P2 M Global Theory NL Frobenius Matrix Uniqueness   smul A 996c2fcd4946 construction uses the P2 M Global Theory NL Frobenius Matrix Uniqueness   smul A 996c2fcd4946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L76-L79

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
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

theorem P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness___smulA_996c2fcd4946 (a : LetA O n) (x : W.DD T) : W.γ T (a • x) = W.γA W.gam a • W.γ T x := by sorry

alias «GlobalTheory».«NL».«FrobeniusMatrixUniqueness».«γ_smulA» := P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness___smulA_996c2fcd4946
