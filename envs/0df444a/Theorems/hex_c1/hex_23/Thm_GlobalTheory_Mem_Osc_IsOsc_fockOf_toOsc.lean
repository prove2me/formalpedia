-- Prove2me | Theorems.hex_c1.hex_23.Thm_GlobalTheory_Mem_Osc_IsOsc_fockOf_toOsc
-- name    : GlobalTheory.Mem.Osc.IsOsc.fockOf_toOsc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:50:50.320655+00:00
-- url     : https://prove2.me/theorems/c1232e88-9918-5347-ae80-1cba5dbe5e18
-- title:
--   Is Osc: fock Of to Osc
-- statement:
--   The Is Osc construction uses the fock Of to Osc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L540-L541
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L540-L541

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

theorem GlobalTheory.Mem.Osc.IsOsc.fockOf_toOsc {F : Fock (Ix P Q)} {Om : T0.G →* (F.H →L[ℂ] F.H)} (h : IsOsc T0 F Om) :
    fockOf h.toOsc = F := by sorry
