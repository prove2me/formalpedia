-- Prove2me | Theorems.hex_c1.hex_29.Thm_GlobalTheory_FrameTransport_conj_unitary
-- name    : GlobalTheory.FrameTransport.conj_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:57.325239+00:00
-- url     : https://prove2.me/theorems/c1297fcf-4c8c-5c09-9b7c-c49e6dbefa6a
-- title:
--   Frame Transport: conj unitary
-- statement:
--   The Frame Transport construction uses the conj unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameConjStandardUnitaryMemUnitaryFiniteAdelic.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameConjStandardUnitaryMemUnitaryFiniteAdelic.lean#L17-L43

import Mathlib
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjStandardUnitaryMemUnitaryFiniteAdelic
import Theorems.hex_08.hex_34.Thm_GlobalTheory_CoefModel_conj_unitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_c8.Thm_GlobalTheory_Mem_InfGroup_conj_unitary
import Theorems.hex_e4.hex_63.Thm_GlobalTheory_MixedSignature_conj_unitary
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open GlobalTheory GlobalTheory.FrameTransport

theorem GlobalTheory.FrameTransport.conj_unitary {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : Type} [Fintype n] [DecidableEq n]
    (s : A →+* A) (t : C →+* C) (u : B →+* B) (ι : A →+* B) (φ : C →+* B)
    (hι : ∀ a, u (ι a) = ι (s a)) (hφ : ∀ c, u (φ c) = φ (t c))
    (P Q J : Matrix n n A) (H : Matrix n n C) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hfr : Formalism.UG.cT s P * J * P = 1) (hH : Formalism.UG.cT t H * H = 1) :
    Formalism.UG.cT u (P.map ι * H.map φ * Q.map ι) * J.map ι * (P.map ι * H.map φ * Q.map ι) = J.map ι := by sorry
