-- Prove2me | Theorems.hex_d1.hex_f0.Thm_GlobalTheory_Proof_dualLocalBases_eigenframe_at_ramifiedPrime_matH_act_adjoint
-- name    : GlobalTheory.Proof.dualLocalBases_eigenframe_at_ramifiedPrime.matH_act_adjoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:03:12.933355+00:00
-- url     : https://prove2.me/theorems/d1f0734d-c81d-54ff-b2d6-697550eb69e3
-- title:
--   dual Local Bases eigenframe at ramified Prime: mat H act adjoint
-- statement:
--   The dual Local Bases eigenframe at ramified Prime construction uses the mat H act adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualLocalBasesEigenframeAtRamifiedPrime.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualLocalBasesEigenframeAtRamifiedPrime.lean#L65-L75

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColR
import Definitions.hex_29.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaInvolutionRealPlacePairsStatement
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralEigenCombination
import Definitions.hex_f9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormLeOneHostBaseModuleAtDStatement
import Definitions.hex_1f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalBasisUnitScalarsExistStatement
import Definitions.hex_a8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualFrameHermitianFormTraceRealPlacesStatement
import Definitions.hex_1f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualFrameColumnsScaledStandardVectorsStatement
import Definitions.hex_19.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualLocalBasesPairDualModRootMinusDStatement
import Definitions.hex_6b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairEmbeddingsCongrModRootMinusDStatement
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualFramePairedBlocksDiagonalModRootStatement
import Definitions.hex_d2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualLocalBasesEigenframeAtRamifiedPrime
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.MainNotions.G (HH)
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.dualLocalBases_eigenframe_at_ramifiedPrime
open GlobalTheory.DFrame

theorem GlobalTheory.Proof.dualLocalBases_eigenframe_at_ramifiedPrime.matH_act_adjoint : ∀ (D : D7) (X : Fields) (s : Seam D X) (N N' : ℕ) (sc : ℝ) (e e' : 𝓞 D.host.E), (e' : D.host.E) = D.host.conj (e : D.host.E) → ∀ x y : DVar X.Tau N N' → ℂ, matH (Formalism.L2.AlgTh.hSc X.Tau N N' sc) (GlobalTheory.DFrame.act D s N N' e x) y = matH (Formalism.L2.AlgTh.hSc X.Tau N N' sc) x (GlobalTheory.DFrame.act D s N N' e' y) := by sorry
