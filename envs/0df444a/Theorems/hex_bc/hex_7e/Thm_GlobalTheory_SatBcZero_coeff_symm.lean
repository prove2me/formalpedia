-- Prove2me | Theorems.hex_bc.hex_7e.Thm_GlobalTheory_SatBcZero_coeff_symm
-- name    : GlobalTheory.SatBcZero.coeff_symm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:06.5166+00:00
-- url     : https://prove2.me/theorems/bc7e39c8-c952-5a5b-b7ee-f09f6ce530d5
-- title:
--   Sat Bc Zero: coeff symm
-- statement:
--   The Sat Bc Zero construction uses the coeff symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarySatakeEqOfSameUnramifiedBaseChange.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarySatakeEqOfSameUnramifiedBaseChange.lean#L71-L79

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_7b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySatakeWeylInvariant
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricFunctionInverseInvariant
import Definitions.hex_3d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySatakeEqOfSameUnramifiedBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatBcZero
open Formalism.UG GlobalTheory.SatakeWeyl

theorem GlobalTheory.SatBcZero.coeff_symm : CoeffSwap ∧ CoeffNeg := by sorry
