-- Prove2me | Theorems.hex_83.hex_cd.Thm_GlobalTheory_EtC_cpost_mk
-- name    : GlobalTheory.EtC.cpost_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:52:44.18566+00:00
-- url     : https://prove2.me/theorems/83cde702-250d-5547-acea-316b37412f94
-- title:
--   Et C: cpost mk
-- statement:
--   The Et C construction uses the cpost mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GalMapMul.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GalMapMul.lean#L49-L50

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {K L M : CochainComplex C ℤ} {m n k : ℤ}

theorem GlobalTheory.EtC.cpost_mk (a : Cocycle K L m) (b : Cocycle L M n) (h : m + n = k) :
    cpost K b m k h (CohomologyClass.mk a) = CohomologyClass.mk (zcomp a b h) := by sorry
