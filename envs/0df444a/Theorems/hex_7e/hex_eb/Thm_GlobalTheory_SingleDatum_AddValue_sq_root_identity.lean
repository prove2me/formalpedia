-- Prove2me | Theorems.hex_7e.hex_eb.Thm_GlobalTheory_SingleDatum_AddValue_sq_root_identity
-- name    : GlobalTheory.SingleDatum.AddValue.sq_root_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:27:23.151322+00:00
-- url     : https://prove2.me/theorems/7eeb5d45-70dd-51a5-a26c-80dc76f8369f
-- title:
--   Add Value: sq root identity
-- statement:
--   The Add Value construction uses the sq root identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SqRootIdentity.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SqRootIdentity.lean#L66-L70

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_40.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaKernelTranslateSumEqClassicalShortSeriesStatement
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignThird
import Definitions.hex_09.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaValueComplexPointEqClassicalTheta
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_9c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordEqOfPerConj
import Definitions.hex_a6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAntilinear
import Definitions.hex_17.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqRootIdentity
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.SingleDatum GlobalTheory.SingleDatum.AddValue

theorem GlobalTheory.SingleDatum.AddValue.sq_root_identity (S m z : ℂ) (hm : m ≠ 0) (hz : z = m * (S * S)) : S = S⁻¹ * (m⁻¹ * z) := by sorry
