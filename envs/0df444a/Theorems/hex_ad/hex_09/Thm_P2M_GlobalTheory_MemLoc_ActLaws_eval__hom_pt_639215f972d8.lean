-- Prove2me | Theorems.hex_ad.hex_09.Thm_P2M_GlobalTheory_MemLoc_ActLaws_eval__hom_pt_639215f972d8
-- name    : P2M_GlobalTheory_MemLoc_ActLaws_eval__hom_pt_639215f972d8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:31:44.359147+00:00
-- url     : https://prove2.me/theorems/ad09c42b-7f43-5854-b286-308a426b05e2
-- title:
--   P2 M Global Theory Mem Loc Act Laws eval  hom pt 639215f972d8: P2 M Global Theory Mem Loc Act Laws eval  hom pt 639215f972d8
-- statement:
--   The P2 M Global Theory Mem Loc Act Laws eval  hom pt 639215f972d8 construction uses the P2 M Global Theory Mem Loc Act Laws eval  hom pt 639215f972d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L37-L53

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem P2M_GlobalTheory_MemLoc_ActLaws_eval__hom_pt_639215f972d8 (I : Ideal R) (hI : I.FG) (K : Ideal S) (f : R →+* S) (hf : I ≤ K.comap f)
    (φ : AdicCompletion I R →+* AdicCompletion K S)
    (hφ : ∀ r, φ (algebraMap R (AdicCompletion I R) r) = algebraMap S (AdicCompletion K S) (f r))
    (n : ℕ) (x : AdicCompletion I R) (y : R) (hy : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) y) :
    AdicCompletion.evalₐ K n (φ x) = Ideal.Quotient.mk (K ^ n) (f y) := by sorry

alias «GlobalTheory».«MemLoc».«ActLaws».«evalₐ_hom_pt» := P2M_GlobalTheory_MemLoc_ActLaws_eval__hom_pt_639215f972d8
