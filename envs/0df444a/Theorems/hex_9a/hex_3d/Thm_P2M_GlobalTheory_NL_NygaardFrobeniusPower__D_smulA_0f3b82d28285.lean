-- Prove2me | Theorems.hex_9a.hex_3d.Thm_P2M_GlobalTheory_NL_NygaardFrobeniusPower__D_smulA_0f3b82d28285
-- name    : P2M_GlobalTheory_NL_NygaardFrobeniusPower__D_smulA_0f3b82d28285
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:52:41.933015+00:00
-- url     : https://prove2.me/theorems/9a3d0a35-4cfc-5ae2-8f37-a87c6ce49eed
-- title:
--   P2 M Global Theory NL Nygaard Frobenius Power  D smul A 0f3b82d28285: P2 M Global Theory NL Nygaard Frobenius Power  D smul A 0f3b82d28285
-- statement:
--   The P2 M Global Theory NL Nygaard Frobenius Power  D smul A 0f3b82d28285 construction uses the P2 M Global Theory NL Nygaard Frobenius Power  D smul A 0f3b82d28285 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionIntegralCocycleAllPlaces.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionIntegralCocycleAllPlaces.lean#L32-L35

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevLawsOfEvLaw
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionIntegralCocycleAllPlaces
import Theorems.hex_7e.hex_44.Thm_P2M_GlobalTheory_HWL_SandProof__D_smulA_601c9b955fb9
import Theorems.hex_d0.hex_eb.Thm_P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness__D_smulA_268db82339de
import Theorems.hex_c9.hex_76.Thm_P2M_GlobalTheory_NL_Heights__D_smulA_bc0b020887c6
import Theorems.hex_eb.hex_32.Thm_P2M_GlobalTheory_NL_InvX__D_smulA_0bc98b081434
import Theorems.hex_b5.hex_27.Thm_P2M_GlobalTheory_NL_PhiFlat__D_smulA_da70eeb73517
import Theorems.hex_95.hex_cc.Thm_P2M_GlobalTheory_Sandwich__D_smulA_af58782e419e
import Theorems.hex_f9.hex_75.Thm_P2M_GlobalTheory_TorsionBoundCompare__D_smulA_89a943bc94b3
import Theorems.hex_80.hex_ec.Thm_P2M_GlobalTheory_WachTensor__D_smulA_a292c0770630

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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.NygaardFrobeniusPower
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_GlobalTheory_NL_NygaardFrobeniusPower__D_smulA_0f3b82d28285 (T : LocLat G Qp LL O) (a : LetA O n) (x : W.DD T) :
    W.φD T (a • x) = W.φA a • W.φD T x := by sorry

alias «GlobalTheory».«NL».«NygaardFrobeniusPower».«φD_smulA» := P2M_GlobalTheory_NL_NygaardFrobeniusPower__D_smulA_0f3b82d28285
