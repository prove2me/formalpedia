-- Prove2me | Theorems.hex_7c.hex_18.Thm_GlobalTheory_IsoCols_exists_norm_eq_neg_one
-- name    : GlobalTheory.IsoCols.exists_norm_eq_neg_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:58.620442+00:00
-- url     : https://prove2.me/theorems/7c188679-7d1a-5e71-be43-a8227600a91c
-- title:
--   Iso Cols: exists norm eq neg one
-- statement:
--   The Iso Cols construction uses the exists norm eq neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L11-L40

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

theorem GlobalTheory.IsoCols.exists_norm_eq_neg_one {k : Type} [Field k] [Finite k] (σ : k →+* k) (hσ : ∀ x, σ (σ x) = x)
    {y : k} (hy : y - σ y ≠ 0) : ∃ a, a * σ a = -1 := by sorry
