-- Prove2me | Theorems.hex_ae.hex_f7.Thm_GlobalTheory_EtC_CyclotomicGlobalSections_exists_cyclotomic_root
-- name    : GlobalTheory.EtC.CyclotomicGlobalSections.exists_cyclotomic_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:14:44.564999+00:00
-- url     : https://prove2.me/theorems/aef7aba8-5418-41f7-aa7e-b24ce27ee7dd
-- title:
--   Cyclotomic Global Sections: exists cyclotomic root
-- statement:
--   The Cyclotomic Global Sections construction uses the exists cyclotomic root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyZeroStrictlyHenselianEquiv.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyZeroStrictlyHenselianEquiv.lean#L8-L36

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_e9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HZeroPullbackTwistBijective
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroStrictlyHenselianEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CyclotomicGlobalSections

theorem GlobalTheory.EtC.CyclotomicGlobalSections.exists_cyclotomic_root (q : ℕ) [NeZero q] (A : Type) [CommRing A] (hA : SH A) (hq : IsUnit (q : A)) :
    ∃ ζ : A, Polynomial.aeval ζ (Polynomial.cyclotomic q ℤ) = 0 := by sorry
