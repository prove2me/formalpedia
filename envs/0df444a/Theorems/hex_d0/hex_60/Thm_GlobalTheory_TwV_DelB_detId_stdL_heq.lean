-- Prove2me | Theorems.hex_d0.hex_60.Thm_GlobalTheory_TwV_DelB_detId_stdL_heq
-- name    : GlobalTheory.TwV.DelB.detId_stdL_heq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:51:45.98275+00:00
-- url     : https://prove2.me/theorems/d060652e-73e9-51f1-a3c6-e23a1182186f
-- title:
--   Del B: det Id std L heq
-- statement:
--   The Del B construction uses the det Id std L heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacterDetIdealKernelLatticeLatticeTuple.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacterDetIdealKernelLatticeLatticeTuple.lean#L12-L17

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeterminantIdealCharacterClassLatticeEqStatement
import Definitions.hex_55.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharDeterminantIdealUnitarySmulSelfDualStatement
import Definitions.hex_e9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeTranslateEqImageClassLatticeStatement
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitaryStatement
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterDetIdealKernelLatticeLatticeTuple
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Indef_IndefRows_detId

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

theorem GlobalTheory.TwV.DelB.detId_stdL_heq (D : D7) {n n' : ℕ} (h : n = n') {L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin n' → D.host.E)} (hL : HEq L L') :
    TaylorLogMetric.detId D (StandardLatticesGL3.stdL D n) L = TaylorLogMetric.detId D (StandardLatticesGL3.stdL D n') L' := by sorry
