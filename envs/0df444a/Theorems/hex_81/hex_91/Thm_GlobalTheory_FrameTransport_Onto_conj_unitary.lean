-- Prove2me | Theorems.hex_81.hex_91.Thm_GlobalTheory_FrameTransport_Onto_conj_unitary
-- name    : GlobalTheory.FrameTransport.Onto.conj_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:37:15.708325+00:00
-- url     : https://prove2.me/theorems/8191f8e2-cf80-535a-9f97-3ad88a5a90cc
-- title:
--   Onto: conj unitary
-- statement:
--   The Onto construction uses the conj unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStandardUnitaryFrameConjEq.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStandardUnitaryFrameConjEq.lean#L51-L61

import Mathlib
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_3f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardUnitaryFrameConjEq
import Theorems.hex_08.hex_34.Thm_GlobalTheory_CoefModel_conj_unitary
import Theorems.hex_60.hex_c8.Thm_GlobalTheory_Mem_InfGroup_conj_unitary
import Theorems.hex_e4.hex_63.Thm_GlobalTheory_MixedSignature_conj_unitary
import Theorems.hex_4e.hex_0b.Thm_GlobalTheory_UnitaryLift_conj_unitary
import Theorems.hex_0c.hex_c3.Thm_GlobalTheory_VolPairExists_conj_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory.FrameTransport
noncomputable section
open GlobalTheory GlobalTheory.FrameTransport GlobalTheory.FrameTransport.Onto

theorem GlobalTheory.FrameTransport.Onto.conj_unitary {R : Type} [CommRing R] (s : R →+* R) {n : ℕ} (J P Pi M : Matrix (Fin n) (Fin n) R)
    (hPPi : P * Pi = 1) (hP : Formalism.UG.cT s P * J * P = 1) (hM : Formalism.UG.cT s M * J * M = J) :
    Formalism.UG.cT s (Pi * M * P) * (Pi * M * P) = 1 := by sorry
