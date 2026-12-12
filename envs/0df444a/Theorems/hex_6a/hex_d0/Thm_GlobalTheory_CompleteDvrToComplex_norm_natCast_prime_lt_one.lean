-- Prove2me | Theorems.hex_6a.hex_d0.Thm_GlobalTheory_CompleteDvrToComplex_norm_natCast_prime_lt_one
-- name    : GlobalTheory.CompleteDvrToComplex.norm_natCast_prime_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:04:57.378557+00:00
-- url     : https://prove2.me/theorems/6ad02a5a-a2f2-531b-9300-74b6c06ea8cf
-- title:
--   Complete Dvr To Complex: norm nat Cast prime lt one
-- statement:
--   The Complete Dvr To Complex construction uses the norm nat Cast prime lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteAlgClosedFieldDvrEmbedding.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteAlgClosedFieldDvrEmbedding.lean#L35-L40

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_49.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormNatEqOne
import Definitions.hex_88.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteAlgClosedFieldDvrEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.CompleteDvrToComplex

theorem GlobalTheory.CompleteDvrToComplex.norm_natCast_prime_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by sorry
