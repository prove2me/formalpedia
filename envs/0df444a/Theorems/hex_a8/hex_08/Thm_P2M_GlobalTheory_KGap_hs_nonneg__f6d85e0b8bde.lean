-- Prove2me | Theorems.hex_a8.hex_08.Thm_P2M_GlobalTheory_KGap_hs_nonneg__f6d85e0b8bde
-- name    : P2M_GlobalTheory_KGap_hs_nonneg__f6d85e0b8bde
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:55:32.146229+00:00
-- url     : https://prove2.me/theorems/a8081b36-5b58-58b4-8227-d9a9c0de3f52
-- title:
--   P2 M Global Theory KGap hs nonneg  f6d85e0b8bde: P2 M Global Theory KGap hs nonneg  f6d85e0b8bde
-- statement:
--   The P2 M Global Theory KGap hs nonneg  f6d85e0b8bde construction uses the P2 M Global Theory KGap hs nonneg  f6d85e0b8bde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsSpanningLieAlgebraCoefSqBound.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsSpanningLieAlgebraCoefSqBound.lean#L29-L30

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
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimensionalPolyV
import Definitions.hex_d7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContDiffMatrixRightInvariantDerivative
import Definitions.hex_4b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSpanningLieAlgebraCoefSqBound
import Theorems.hex_1f.hex_ee.Thm_P2M_GlobalTheory_NearUnitaryExp_hs_nonneg__e0c2960230ee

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
open GlobalTheory.KFourier MeasureTheory
open GlobalTheory GlobalTheory.KGap

theorem P2M_GlobalTheory_KGap_hs_nonneg__f6d85e0b8bde {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ Formalism.REAL.hs Y := by sorry

alias «GlobalTheory».«KGap».«hs_nonneg'» := P2M_GlobalTheory_KGap_hs_nonneg__f6d85e0b8bde
