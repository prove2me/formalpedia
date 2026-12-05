-- Prove2me | Theorems.hex_56.hex_48.Thm_P2M_GlobalTheory_RankOneReduction__D_smulA_9e5ed503fcaf
-- name    : P2M_GlobalTheory_RankOneReduction__D_smulA_9e5ed503fcaf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:02.102161+00:00
-- url     : https://prove2.me/theorems/5648854b-c4ce-52a9-ab65-b8521dcf17e8
-- title:
--   P2 M Global Theory Rank One Reduction  D smul A 9e5ed503fcaf: P2 M Global Theory Rank One Reduction  D smul A 9e5ed503fcaf
-- statement:
--   The P2 M Global Theory Rank One Reduction  D smul A 9e5ed503fcaf construction uses the P2 M Global Theory Rank One Reduction  D smul A 9e5ed503fcaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankOneReductionFrobeniusPullbackEqShift.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankOneReductionFrobeniusPullbackEqShift.lean#L134-L137

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
import Theorems.hex_c5.hex_36.Thm_P2M_GlobalTheory_WachTie_MatF__D_smulA_85e4617f0208

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    {W : LocWach PD LL O v n₀} {k : Type} [Field k] [Algebra O k]

theorem P2M_GlobalTheory_RankOneReduction__D_smulA_9e5ed503fcaf (T : LocLat G Qp LL O) (a : LetA O n₀) (x : W.DD T) :
    W.φD T (a • x) = W.φA a • W.φD T x := by sorry

alias «GlobalTheory».«RankOneReduction».«φD_smulA» := P2M_GlobalTheory_RankOneReduction__D_smulA_9e5ed503fcaf
