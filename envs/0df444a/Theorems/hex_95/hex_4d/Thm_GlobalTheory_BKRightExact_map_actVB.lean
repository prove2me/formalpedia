-- Prove2me | Theorems.hex_95.hex_4d.Thm_GlobalTheory_BKRightExact_map_actVB
-- name    : GlobalTheory.BKRightExact.map_actVB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:36:27.392251+00:00
-- url     : https://prove2.me/theorems/954d30ce-e730-5a7a-bdcb-5097a74bd9d7
-- title:
--   BKRight Exact: map act VB
-- statement:
--   The BKRight Exact construction uses the map act VB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoRightExact.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoRightExact.lean#L96-L103

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_03.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystallineStatement
import Definitions.hex_16.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPairStatement
import Definitions.hex_c9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLiftStatement
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.BKRightExact
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
variable (f : V →ₗ[LL] V')

theorem GlobalTheory.BKRightExact.map_actVB {ρ : Representation LL G V} {ρ' : Representation LL G V'}
    (hf : ∀ g x, f (ρ g x) = ρ' g (f x)) (g : G) (x : V ⊗[Qp] B) :
    AlgebraTensorModule.map f (LinearMap.id : B →ₗ[Qp] B) (actVB PD ρ g x) =
      actVB PD ρ' g (AlgebraTensorModule.map f (LinearMap.id : B →ₗ[Qp] B) x) := by sorry
