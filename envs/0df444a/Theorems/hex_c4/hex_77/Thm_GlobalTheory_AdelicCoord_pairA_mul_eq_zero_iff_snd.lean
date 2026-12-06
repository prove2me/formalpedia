-- Prove2me | Theorems.hex_c4.hex_77.Thm_GlobalTheory_AdelicCoord_pairA_mul_eq_zero_iff_snd
-- name    : GlobalTheory.AdelicCoord.pairA_mul_eq_zero_iff_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:56:07.203481+00:00
-- url     : https://prove2.me/theorems/c477dd44-441b-5d8a-ba17-24931b0a5ab6
-- title:
--   Adelic Coord: pair A mul eq zero iff snd
-- statement:
--   The Adelic Coord construction uses the pair A mul eq zero iff snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLinearCoordinatesContinuousKeepParts.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLinearCoordinatesContinuousKeepParts.lean#L29-L37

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
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.AdelicCoord.pairA_mul_eq_zero_iff_snd (a : AF F) : pairA F 0 1 * a = 0 ↔ sndA F a = 0 := by sorry
