-- Prove2me | Theorems.hex_b0.hex_29.Thm_GlobalTheory_TwV_DelB_reV_rfl
-- name    : GlobalTheory.TwV.DelB.reV_rfl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:50:16.92594+00:00
-- url     : https://prove2.me/theorems/b029dc31-b38b-5cfe-a368-7f1a7dee42af
-- title:
--   Del B: re V rfl
-- statement:
--   The Del B construction uses the re V rfl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelFunctionLatticeTuplePairEqAdelic.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelFunctionLatticeTuplePairEqAdelic.lean#L15-L17

import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_7e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelFunctionLatticeTuplePairEqAdelic
import Theorems.hex_2c.hex_f9.Thm_Formalism_L2_Forms_reV_rfl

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
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB

theorem GlobalTheory.TwV.DelB.reV_rfl {D : D7} {a b : ℕ} (G : TaylorLogMetric.VC D a b → ℂ) : reV (rfl : a = a) (rfl : b = b) G = G := by sorry
