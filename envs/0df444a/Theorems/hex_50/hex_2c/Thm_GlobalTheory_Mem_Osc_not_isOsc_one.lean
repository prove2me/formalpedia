-- Prove2me | Theorems.hex_50.hex_2c.Thm_GlobalTheory_Mem_Osc_not_isOsc_one
-- name    : GlobalTheory.Mem.Osc.not_isOsc_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:50:51.787131+00:00
-- url     : https://prove2.me/theorems/502c0249-0926-558b-8360-9960a0078200
-- title:
--   Osc: not is Osc one
-- statement:
--   The Osc construction uses the not is Osc one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L557-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L557-L564

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Osc
attribute [instance] Fock.nacg Fock.ips Fock.cs
open MvPolynomial GlobalTheory.Oscillator
variable {P Q : ℕ} {T0 : GrpData P Q}

theorem GlobalTheory.Mem.Osc.not_isOsc_one (T0 : GrpData 1 0) (F : Fock (Ix 1 0)) : ¬ IsOsc T0 F 1 := by sorry
