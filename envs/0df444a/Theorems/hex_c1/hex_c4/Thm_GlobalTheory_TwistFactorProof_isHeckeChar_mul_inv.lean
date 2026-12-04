-- Prove2me | Theorems.hex_c1.hex_c4.Thm_GlobalTheory_TwistFactorProof_isHeckeChar_mul_inv
-- name    : GlobalTheory.TwistFactorProof.isHeckeChar_mul_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:47:57.473638+00:00
-- url     : https://prove2.me/theorems/c1c412c2-90a0-5e59-aff6-e5fb3923a5c1
-- title:
--   Twist Factor Proof: is Hecke Char mul inv
-- statement:
--   The Twist Factor Proof construction uses the is Hecke Char mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHeckeCharMulInv.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHeckeCharMulInv.lean#L34-L36

import Mathlib
import Definitions.hex_d8.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTwistColumns
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctionsStatement
import Definitions.hex_1f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharactersStatement
import Definitions.hex_c3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeCharMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistFactorProof
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTwistColumns
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.TwistFactorProof.isHeckeChar_mul_inv {χ η : (AE D)ˣ →* Circle} (hχ : IsHeckeChar D χ) (hη : IsHeckeChar D η) :
    IsHeckeChar D (χ * η⁻¹) := by sorry
