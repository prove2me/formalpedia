-- Prove2me | Theorems.hex_c7.hex_25.Thm_GlobalTheory_Osc_isDer
-- name    : GlobalTheory.Osc.isDer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:07:44.581613+00:00
-- url     : https://prove2.me/theorems/c725d3f4-2527-5809-9567-11e53fce4ffa
-- title:
--   Osc: is Der
-- statement:
--   The Osc construction uses the is Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L313-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L313-L314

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

theorem GlobalTheory.Osc.isDer (O : Osc P Q T0) {Z : Mat P Q} (hZ : Z ∈ upq P Q) (f : OscPol P Q) :
    IsDer T0 O.Om Z (O.ι f) (O.ι (oscAct P Q Z f)) := by sorry
