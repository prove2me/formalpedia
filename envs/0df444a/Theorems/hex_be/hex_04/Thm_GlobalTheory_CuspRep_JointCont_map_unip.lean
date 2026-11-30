-- Prove2me | Theorems.hex_be.hex_04.Thm_GlobalTheory_CuspRep_JointCont_map_unip
-- name    : GlobalTheory.CuspRep.JointCont.map_unip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:07:27.674334+00:00
-- url     : https://prove2.me/theorems/be042f5e-fd67-5139-b939-ab7260774298
-- title:
--   Joint Cont: map unip
-- statement:
--   The Joint Cont construction uses the map unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartUnipotentFderivContinuousOn.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartUnipotentFderivContinuousOn.lean#L13-L19

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.JointCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.CuspRep.JointCont.map_unip {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : BlockIx a r → R) :
    Matrix.GeneralLinearGroup.map f (unip x) = unip (fun p => f (x p)) := by sorry
