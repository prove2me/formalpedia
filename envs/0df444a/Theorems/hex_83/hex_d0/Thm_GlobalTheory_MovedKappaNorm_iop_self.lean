-- Prove2me | Theorems.hex_83.hex_d0.Thm_GlobalTheory_MovedKappaNorm_iop_self
-- name    : GlobalTheory.MovedKappaNorm.iop_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:49:03.20459+00:00
-- url     : https://prove2.me/theorems/83d00b36-9a42-5b5a-bd40-0d2604d0a579
-- title:
--   Moved Kappa Norm: iop self
-- statement:
--   The Moved Kappa Norm construction uses the iop self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetScalarUnitModulus.lean#L281-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetScalarUnitModulus.lean#L281-L286

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuum
import Definitions.hex_c9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitScalarFourier
import Definitions.hex_2e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedThetaFamilyVectorsLatticesThetaZero
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_e9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLatticesFormSelfDualTriples
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlaces
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_84.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnLatticeComapEqStandardLattice
import Definitions.hex_0f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionPeriodicNormFiniteSqIntegral
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableIntertwiningPair
import Definitions.hex_a1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetScalarUnitModulus
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_a5.Thm_GlobalTheory_NormSum_VacInt_iop_self
import Theorems.hex_54.hex_cf.Thm_GlobalTheory_NormSum_VacMove_iop_self
import Theorems.hex_fb.hex_a0.Thm_GlobalTheory_ThetaTriple_iop_self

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
open GlobalTheory GlobalTheory.MovedKappaNorm

theorem GlobalTheory.MovedKappaNorm.iop_self {D : D7} {δ t0 : ℂ} (hC : Crv D D.host.ccK δ) {N N' : ℕ} {e0 : VC D N N' → ℂ}
    (he0 : oddE0 D D.host.ccK δ t0 N N' e0) :
    Iop D (tor0 D D.host.ccK δ) (La0 D (tor0 D D.host.ccK δ) N N')
      (La D (tor0 D D.host.ccK δ) (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N')) e0 = e0 := by sorry
