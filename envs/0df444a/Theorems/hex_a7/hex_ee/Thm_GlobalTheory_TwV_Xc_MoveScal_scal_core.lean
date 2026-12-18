-- Prove2me | Theorems.hex_a7.hex_ee.Thm_GlobalTheory_TwV_Xc_MoveScal_scal_core
-- name    : GlobalTheory.TwV.Xc.MoveScal.scal_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:49:45.07626+00:00
-- url     : https://prove2.me/theorems/a7eecc5f-7464-5aab-a4b9-431790de4138
-- title:
--   Move Scal: scal core
-- statement:
--   The Move Scal construction uses the scal core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleMoveScalarPowerOfP.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleMoveScalarPowerOfP.lean#L34-L48

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_55.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeMovedLatticeTupleStatement
import Definitions.hex_8a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharDeterminantIdealUnitarySmulSelfDual
import Definitions.hex_11.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueArithmeticElementAtSiteStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SystemWeightsEqShiftedCharacterExponentsStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_a4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleMoveScalarPowerOfP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.MoveScal

theorem GlobalTheory.TwV.Xc.MoveScal.scal_core {Mp Mg ML Mk χk P x y : ℂ} (e1 e1' e2 n2 : ℤ) (hMg : Mg ≠ 0) (hMk : Mk ≠ 0) (hχ : χk ≠ 0)
    (hP : P ≠ 0) :
    Mp * (Mg * ML * Mk)⁻¹ * (P⁻¹ * x) ^ (-e1) * y ^ e1' * ((P⁻¹ * x) ^ e2 * y ^ (-n2))⁻¹ * (Mk * χk⁻¹) *
        (χk * Mg * P ^ (-(e1 + e2))) =
      Mp * ML⁻¹ * x ^ (-e1) * y ^ e1' * (x ^ e2 * y ^ (-n2))⁻¹ := by sorry
