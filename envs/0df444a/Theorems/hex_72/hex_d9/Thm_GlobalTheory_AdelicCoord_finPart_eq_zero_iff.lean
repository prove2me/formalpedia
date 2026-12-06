-- Prove2me | Theorems.hex_72.hex_d9.Thm_GlobalTheory_AdelicCoord_finPart_eq_zero_iff
-- name    : GlobalTheory.AdelicCoord.finPart_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:06:11.128477+00:00
-- url     : https://prove2.me/theorems/72d93fff-8b0b-5aec-b07b-a1010dd22379
-- title:
--   Adelic Coord: fin Part eq zero iff
-- statement:
--   The Adelic Coord construction uses the fin Part eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLinearCoordinatesContinuousKeepParts.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLinearCoordinatesContinuousKeepParts.lean#L111-L114

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_2c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousKeepParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory.ThetaTransform
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdelicCoord
variable (D : D7)

theorem GlobalTheory.AdelicCoord.finPart_eq_zero_iff (z : AE D) : finPart D z = 0 ↔ pairA D.host.F 0 1 • z = 0 := by sorry
