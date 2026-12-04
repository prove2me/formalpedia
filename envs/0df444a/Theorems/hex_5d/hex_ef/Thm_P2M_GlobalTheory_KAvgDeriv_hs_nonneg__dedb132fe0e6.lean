-- Prove2me | Theorems.hex_5d.hex_ef.Thm_P2M_GlobalTheory_KAvgDeriv_hs_nonneg__dedb132fe0e6
-- name    : P2M_GlobalTheory_KAvgDeriv_hs_nonneg__dedb132fe0e6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:49:57.932917+00:00
-- url     : https://prove2.me/theorems/5def2ca1-01c2-57f9-90f9-55199ae76c83
-- title:
--   P2 M Global Theory KAvg Deriv hs nonneg  dedb132fe0e6: P2 M Global Theory KAvg Deriv hs nonneg  dedb132fe0e6
-- statement:
--   The P2 M Global Theory KAvg Deriv hs nonneg  dedb132fe0e6 construction uses the P2 M Global Theory KAvg Deriv hs nonneg  dedb132fe0e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/AvgDerFamGrowth.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/AvgDerFamGrowth.lean#L27-L29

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
import Definitions.hex_7f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubLeOfDerivIcc
import Definitions.hex_eb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AvgDerFamGrowth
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
open MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KAvgDeriv
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_KAvgDeriv_hs_nonneg__dedb132fe0e6 (g : GlobalTheory.TypeSum.Mx n) : 0 ≤ hs g := by sorry

alias «GlobalTheory».«KAvgDeriv».«hs_nonneg'» := P2M_GlobalTheory_KAvgDeriv_hs_nonneg__dedb132fe0e6
