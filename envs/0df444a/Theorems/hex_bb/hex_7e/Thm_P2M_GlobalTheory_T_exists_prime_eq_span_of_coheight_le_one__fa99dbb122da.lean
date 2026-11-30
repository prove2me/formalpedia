-- Prove2me | Theorems.hex_bb.hex_7e.Thm_P2M_GlobalTheory_T_exists_prime_eq_span_of_coheight_le_one__fa99dbb122da
-- name    : P2M_GlobalTheory_T_exists_prime_eq_span_of_coheight_le_one__fa99dbb122da
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:55:52.63922+00:00
-- url     : https://prove2.me/theorems/bb7e0b0e-6998-5d20-8a70-7f70c016dc88
-- title:
--   P2 M Global Theory T exists prime eq span of coheight le one  fa99dbb122da: P2 M Global Theory T exists prime eq span of coheight le one  fa99dbb122da
-- statement:
--   The P2 M Global Theory T exists prime eq span of coheight le one  fa99dbb122da construction uses the P2 M Global Theory T exists prime eq span of coheight le one  fa99dbb122da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeEqSpanOfCoheightLeOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeEqSpanOfCoheightLeOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_85.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeEqSpanOfCoheightLeOne
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Definitions.hex_28.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeEqSpanOfCoheightLeOneStatement
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_prime_eq_span_of_coheight_le_one__fa99dbb122da : ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (X : Scheme.{0}) (q : X ⟶ Sp R), GeneralizingMap q → ∀ x : X, Order.coheight x ≤ 1 → (q x).asIdeal ≠ ⊥ → ∃ π : R, Prime π ∧ (q x).asIdeal = Ideal.span {π} := by sorry

alias «GlobalTheory».«T».«exists_prime_eq_span_of_coheight_le_one'» := P2M_GlobalTheory_T_exists_prime_eq_span_of_coheight_le_one__fa99dbb122da
