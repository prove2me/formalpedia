-- Prove2me | Theorems.hex_ae.hex_64.Thm_GlobalTheory_ParIndex_hermitianSpace_standard_lattice_span_eq_top
-- name    : GlobalTheory.ParIndex.hermitianSpace_standard_lattice_span_eq_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:30:37.292792+00:00
-- url     : https://prove2.me/theorems/ae647749-3dff-59ee-8c76-c6c79fc30393
-- title:
--   Par Index: hermitian Space standard lattice span eq top
-- statement:
--   The Par Index construction uses the hermitian Space standard lattice span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexLevelSelfDualStabilizerEqProdLocal.lean#L32-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexLevelSelfDualStabilizerEqProdLocal.lean#L32-L53

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_f9.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsGen
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesUnionTwistPlacesSplitDisjointStatement
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeLevelEqUnitaryInfFrameStabilizerStatement
import Definitions.hex_c7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardBlockUpperTriangularSubgroupOfTopBlockStatement
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
noncomputable section
open GlobalTheory GlobalTheory.ParIndex

theorem GlobalTheory.ParIndex.hermitianSpace_standard_lattice_span_eq_top (D : D7) (V : HSp D) :
    Submodule.span D.host.E (L0c D V) = ⊤ := by sorry
