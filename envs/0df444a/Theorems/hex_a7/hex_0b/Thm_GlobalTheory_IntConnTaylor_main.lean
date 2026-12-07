-- Prove2me | Theorems.hex_a7.hex_0b.Thm_GlobalTheory_IntConnTaylor_main
-- name    : GlobalTheory.IntConnTaylor.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:58:01.82148+00:00
-- url     : https://prove2.me/theorems/a70b8c6e-9d62-5598-a150-5d759e9ae5b6
-- title:
--   Int Conn Taylor: main
-- statement:
--   The Int Conn Taylor construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralConnectionTaylorFormulaTameBreuilKisin.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralConnectionTaylorFormulaTameBreuilKisin.lean#L16-L32

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTaylorShiftFrobeniusTwoVariableCompatibleStatement
import Definitions.hex_d4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusStratificationCoeffEqConnectionPowStatement
import Definitions.hex_1a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCrystalStratificationMatrixStatement
import Definitions.hex_39.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisDividedTaylorExpansionFrobeniusBasisStatement
import Definitions.hex_cf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTaylorFormulaBreuilKisinLatticeStatement
import Definitions.hex_3c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralConnectionTaylorFormulaTameBreuilKisin
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_b4.hex_44.Thm_GlobalTheory_AcrisPrism_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c0.hex_d8.Thm_GlobalTheory_BKBasis_main
import Theorems.hex_91.hex_28.Thm_GlobalTheory_BKCoord_main
import Theorems.hex_fa.hex_d9.Thm_GlobalTheory_BKGal_StableFix_main
import Theorems.hex_51.hex_e9.Thm_GlobalTheory_BKReal_OfCrystal_main
import Theorems.hex_8f.hex_70.Thm_GlobalTheory_CrysGalValue_main
import Theorems.hex_be.hex_72.Thm_GlobalTheory_CrysIndep_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_d5.hex_a3.Thm_GlobalTheory_Prism_LocalValue_main
import Theorems.hex_f7.hex_15.Thm_GlobalTheory_TaylorBasis_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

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
open GlobalTheory GlobalTheory.IntConnTaylor

theorem GlobalTheory.IntConnTaylor.main : GlobalTheory.Published.BhattScholzeCrystallineLattices → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a], l ≠ 2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod ↥(OL LL) ↥LL.1 l e a ι) (T : QLat LL) (I : Ident (thetaW a LL) ϖ P T), IsBK (T := resF T (ϖ.field a)) (I.res (inclG (ϖ.field a)) (continuous_subtype_val.subtype_mk _)) → ∃ C : Conn P, C.nabla = P.nabla ∧ Ident.Taylor (T := resF T (ϖ.field a)) (I.res (inclG (ϖ.field a)) (continuous_subtype_val.subtype_mk _)) C := by sorry
