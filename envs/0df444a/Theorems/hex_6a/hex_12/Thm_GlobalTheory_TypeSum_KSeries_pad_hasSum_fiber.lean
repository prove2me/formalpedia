-- Prove2me | Theorems.hex_6a.hex_12.Thm_GlobalTheory_TypeSum_KSeries_pad_hasSum_fiber
-- name    : GlobalTheory.TypeSum.KSeries.pad_hasSum_fiber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:36:42.041554+00:00
-- url     : https://prove2.me/theorems/6a1205d1-3bc4-5b76-bb10-3cb81d862e8c
-- title:
--   KSeries: pad has Sum fiber
-- statement:
--   The KSeries construction uses the pad has Sum fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/DiscreteSeriesCoeffSeriesOfKTypeProjections.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/DiscreteSeriesCoeffSeriesOfKTypeProjections.lean#L67-L73

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Definitions.hex_8e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCf
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRightKFourierSeriesUnitaryModerateGrowthStatement
import Definitions.hex_2f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCommonGrowthExponentGKDiscreteSeriesStatement
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DiscreteSeriesCoeffSeriesOfKTypeProjections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.KSeries

theorem GlobalTheory.TypeSum.KSeries.pad_hasSum_fiber {α : Type} [AddCommMonoid α] [TopologicalSpace α] (q : ℕ → ℕ)
    (a : (i : ℕ) → Fin (q i) → α) (i : ℕ) : HasSum (fun r => pad q a (i, r)) (∑ r, a i r) := by sorry
