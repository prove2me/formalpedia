-- Prove2me | Theorems.hex_6e.hex_51.Thm_GlobalTheory_InducedSectionsSpanStatement_actVB_res
-- name    : GlobalTheory.InducedSectionsSpanStatement.actVB_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:27:24.276172+00:00
-- url     : https://prove2.me/theorems/6e5193df-2862-42e4-a0b1-57dc17035fbf
-- title:
--   Induced Sections Span Statement: act VB res
-- statement:
--   The Induced Sections Span Statement construction uses the act VB res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictionCorestrictionH1f.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictionCorestrictionH1f.lean#L151-L158

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferCocycleFormula
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferContinuousOfContinuousOn
import Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedSectionsSpanStatement
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL]
variable {K₀ K K₀' K' : Type} [Field K₀] [Field K] [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B] [Algebra K₀' BdR] [Algebra K' BdR]
    [IsScalarTower Qp K' BdR] [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]

theorem GlobalTheory.InducedSectionsSpanStatement.actVB_res (PD : PeriodData G Qp K₀ K B BdR) (PD' : PeriodData G' Qp K₀' K' B BdR)
    (ι : G →* G') (hι : Continuous ι) (hact : ∀ g b, PD.actB g b = PD'.actB (ι g) b)
    (T : LocLat G' Qp LL O) (g : G) (x : T.V ⊗[Qp] B) :
    actVB PD (LiftingTheory.resLoc ι hι T).ρ g x = actVB PD' T.ρ (ι g) x := by sorry
