-- Prove2me | Theorems.hex_58.hex_55.Thm_P2M_LateralTheory_EtaleFoundations_ev_zero__01fdcb0fd9ad
-- name    : P2M_LateralTheory_EtaleFoundations_ev_zero__01fdcb0fd9ad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:48.233431+00:00
-- url     : https://prove2.me/theorems/58555bc3-b475-5b07-86fc-38d7e485f43a
-- title:
--   P2 M Lateral Theory Etale Foundations ev zero  01fdcb0fd9ad: P2 M Lateral Theory Etale Foundations ev zero  01fdcb0fd9ad
-- statement:
--   The P2 M Lateral Theory Etale Foundations ev zero  01fdcb0fd9ad construction uses the P2 M Lateral Theory Etale Foundations ev zero  01fdcb0fd9ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsForPairing.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsForPairing.lean#L38-L43

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a0.hex_5b.Def_Development_EtaleCohomology_TateTwists_EtaleCupCompatibleWithCoefficientMapsOfSpec
import Definitions.hex_98.hex_63.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsForPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_ev_zero__01fdcb0fd9ad {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ}
    (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (0 : Cochain ((chains R).obj E) I n) p s h U x = 0 := by sorry

alias «LateralTheory».«EtaleFoundations».«ev_zero'» := P2M_LateralTheory_EtaleFoundations_ev_zero__01fdcb0fd9ad
