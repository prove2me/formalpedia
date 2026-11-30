-- Prove2me | Theorems.hex_d0.hex_17.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RepresentationOverSumChar_isComplement_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar.isComplement_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:08:55.588464+00:00
-- url     : https://prove2.me/theorems/d017fb61-e9c5-5351-92a3-85d6fd099279
-- title:
--   Representation Over Sum Char: is Complement iff
-- statement:
--   The Representation Over Sum Char construction uses the is Complement iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationOverSumChar.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationOverSumChar.lean#L101-L108

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)

theorem GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar.isComplement_iff (i : N.Loc) (π : N.X i) (ρ : GE N →* GL (Fin R.r) (N.O i)) :
    IsComplement N i π ρ ↔ IsRx N i π (sumChi N i ρ) := by sorry
