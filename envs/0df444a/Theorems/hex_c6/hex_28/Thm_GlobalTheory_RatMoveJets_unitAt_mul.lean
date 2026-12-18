-- Prove2me | Theorems.hex_c6.hex_28.Thm_GlobalTheory_RatMoveJets_unitAt_mul
-- name    : GlobalTheory.RatMoveJets.unitAt_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:37:40.753684+00:00
-- url     : https://prove2.me/theorems/c6284ee2-9406-58e2-af8e-6171ca69f3f3
-- title:
--   Rat Move Jets: unit At mul
-- statement:
--   The Rat Move Jets construction uses the unit At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetScalarRationalTranslate.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetScalarRationalTranslate.lean#L31-L41

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_26.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticesSelfDualMovedPair
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableIntertwiningPair
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuum
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_53.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetKapIff
import Definitions.hex_ce.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryCoordinateOfRationalPointDefiniteVeStatement
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeCoordsRationalPointMulEqCoordMatrixStatement
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableThetaLocalSum
import Definitions.hex_2f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenRankSelfDualUnitaryStatement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetScalarRationalTranslate
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_b8.Thm_Formalism_L2_Th1_E_Ser_unitAt_mul
import Theorems.hex_32.hex_33.Thm_PI_TwistedEisensteinNonvanishing_W_unitAt_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.RatMoveJets

theorem GlobalTheory.RatMoveJets.unitAt_mul {q : ℕ} [Fact q.Prime] {a b : ℂ} (ha : Mod1All a) (hb : Mod1All b) (hua : GlobalTheory.MovedKappaEx.UnitAt q a)
    (hub : GlobalTheory.MovedKappaEx.UnitAt q b) : GlobalTheory.MovedKappaEx.UnitAt q (a * b) := by sorry
