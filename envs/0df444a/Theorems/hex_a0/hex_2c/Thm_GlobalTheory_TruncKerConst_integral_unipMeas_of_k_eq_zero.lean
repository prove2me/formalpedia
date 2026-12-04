-- Prove2me | Theorems.hex_a0.hex_2c.Thm_GlobalTheory_TruncKerConst_integral_unipMeas_of_k_eq_zero
-- name    : GlobalTheory.TruncKerConst.integral_unipMeas_of_k_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:17:41.856411+00:00
-- url     : https://prove2.me/theorems/a02cf68b-9b0a-5d7b-aac0-84f541118f77
-- title:
--   Trunc Ker Const: integral unip Meas of k eq zero
-- statement:
--   The Trunc Ker Const construction uses the integral unip Meas of k eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncatedKernelOrbitSum.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncatedKernelOrbitSum.lean#L40-L55

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_34.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncatedKernelOrbitSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.TruncKerConst
variable {D : D7} {V : HSp D}

theorem GlobalTheory.TruncKerConst.integral_unipMeas_of_k_eq_zero (𝔉 : IsoFlag V) (h : 𝔉.k = 0) (φ : GA D V → ℂ) :
    ∫ n : NA 𝔉, φ n ∂unipMeas 𝔉 = φ 1 := by sorry
