-- Prove2me | Theorems.hex_ce.hex_14.Thm_GlobalTheory_IsoCols_exists_pair_seq
-- name    : GlobalTheory.IsoCols.exists_pair_seq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:57.572135+00:00
-- url     : https://prove2.me/theorems/ce141004-83e9-5857-90b0-045ea9e068d1
-- title:
--   Iso Cols: exists pair seq
-- statement:
--   The Iso Cols construction uses the exists pair seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L42-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L42-L95

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CharDepth GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.IsoCols

theorem GlobalTheory.IsoCols.exists_pair_seq {R : Type} [CommRing R] (bar : R ≃+* R) (hbb : ∀ x, bar (bar x) = x) (w : Ideal R)
    [hw : w.IsMaximal] [Finite (R ⧸ w)] {y : R} (hy : y - bar y ∉ w) :
    ∃ u a : ℕ → R, (∀ k, u k - 1 ∈ w ^ k) ∧ (∀ k, a (k + 1) - a k ∈ w ^ k) ∧
      ∀ k, u k * bar (u k) + a k * bar (a k) ∈ w ^ k := by sorry
