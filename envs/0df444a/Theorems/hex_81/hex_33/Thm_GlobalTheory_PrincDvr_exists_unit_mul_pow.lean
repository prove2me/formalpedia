-- Prove2me | Theorems.hex_81.hex_33.Thm_GlobalTheory_PrincDvr_exists_unit_mul_pow
-- name    : GlobalTheory.PrincDvr.exists_unit_mul_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:37:19.664033+00:00
-- url     : https://prove2.me/theorems/81330709-c21a-51ce-ab64-51e9e2d2b8aa
-- title:
--   Princ Dvr: exists unit mul pow
-- statement:
--   The Princ Dvr construction uses the exists unit mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHomCompleteDVRPrincipalMaximalIdeal.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHomCompleteDVRPrincipalMaximalIdeal.lean#L22-L42

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_51.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteDvrInjectiveLocal
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHomCompleteDVRPrincipalMaximalIdeal
import Theorems.hex_74.hex_63.Thm_GlobalTheory_GaloisPowerRoots_exists_unit_mul_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrincDvr
variable {B : Type} [CommRing B] [IsLocalRing B] {ϖ : B}

theorem GlobalTheory.PrincDvr.exists_unit_mul_pow (hm : maximalIdeal B = Ideal.span {ϖ}) (x : B) (hx : x ∉ powInf ϖ) :
    ∃ (n : ℕ) (u : Bˣ), x = u * ϖ ^ n := by sorry
