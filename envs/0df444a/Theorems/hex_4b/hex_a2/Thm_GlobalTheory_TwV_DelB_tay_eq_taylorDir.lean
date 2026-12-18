-- Prove2me | Theorems.hex_4b.hex_a2.Thm_GlobalTheory_TwV_DelB_tay_eq_taylorDir
-- name    : GlobalTheory.TwV.DelB.tay_eq_taylorDir
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:44:23.866573+00:00
-- url     : https://prove2.me/theorems/4ba26229-1e49-54c6-b0c0-969f63bf8f98
-- title:
--   Del B: tay eq taylor Dir
-- statement:
--   The Del B construction uses the tay eq taylor Dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TaylorSeriesMatrixPullbackEqLinearSubstitution.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TaylorSeriesMatrixPullbackEqLinearSubstitution.lean#L30-L33

import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_ad.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TaylorDirLinear
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TaylorSeriesMatrixPullbackEqLinearSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB

theorem GlobalTheory.TwV.DelB.tay_eq_taylorDir (D : D7) {a b : ℕ} (G : TaylorLogMetric.VC D a b → ℂ) :
    tay G = taylorDir (Formalism.MainNotions.TaylorLogMetric.coordV D) G := by sorry
