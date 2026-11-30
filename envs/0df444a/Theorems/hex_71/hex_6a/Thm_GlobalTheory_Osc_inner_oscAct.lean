-- Prove2me | Theorems.hex_71.hex_6a.Thm_GlobalTheory_Osc_inner_oscAct
-- name    : GlobalTheory.Osc.inner_oscAct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:55:21.969607+00:00
-- url     : https://prove2.me/theorems/716a351c-9f8a-5f2f-9391-7d05773f41e8
-- title:
--   Osc: inner osc Act
-- statement:
--   The Osc construction uses the inner osc Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L309-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L309-L311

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
open GlobalTheory
open Formalism.BasicNotions.TH MvPolynomial GlobalTheory.FockAlg
open scoped Matrix
open Oscillator
attribute [instance] Osc.nacg Osc.ips Osc.cs
open GlobalTheory.Osc
variable {P Q : ℕ} {T0 : GrpData P Q}

theorem GlobalTheory.Osc.inner_oscAct (O : Osc P Q T0) (Z : Mat P Q) (f g : OscPol P Q) :
    inner ℂ (O.ι (oscAct P Q Z f)) (O.ι g) = inner ℂ (O.ι f) (O.ι (oscAct P Q (adjZ Z) g)) := by sorry
