-- Prove2me | Theorems.hex_cc.hex_3c.Thm_GlobalTheory_PolynomialPushoutEquivalence_eqv_iso
-- name    : GlobalTheory.PolynomialPushoutEquivalence.eqv_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T16:14:06.626444+00:00
-- url     : https://prove2.me/theorems/cc3c5c4d-21d9-51bb-9dd5-f58b865198ca
-- title:
--   Polynomial Pushout Equivalence: eqv iso
-- statement:
--   The Polynomial Pushout Equivalence construction uses the eqv iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutPoly.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutPoly.lean#L9-L14

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open GlobalTheory GlobalTheory.PolynomialPushoutEquivalence

theorem GlobalTheory.PolynomialPushoutEquivalence.eqv_iso (R : Type) [CommRing R] {E E' : Spc} (f : E ⟶ E') [IsIso f] (F : Shv R) : Eqv R f F := by sorry
