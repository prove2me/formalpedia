-- Prove2me | Theorems.hex_bb.hex_e9.Thm_GlobalTheory_IsoCols_bar_bar
-- name    : GlobalTheory.IsoCols.bar_bar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:09:28.482309+00:00
-- url     : https://prove2.me/theorems/bbe9e7f3-315c-48ff-9080-a23ab576d86c
-- title:
--   Iso Cols: bar bar
-- statement:
--   The Iso Cols construction uses the bar bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L157-L159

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.IsoCols.bar_bar (H : Host E) (x : 𝓞 E) : H.bar (H.bar x) = x := by sorry
