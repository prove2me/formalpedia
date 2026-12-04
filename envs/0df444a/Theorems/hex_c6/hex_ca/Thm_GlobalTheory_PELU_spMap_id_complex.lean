-- Prove2me | Theorems.hex_c6.hex_ca.Thm_GlobalTheory_PELU_spMap_id_complex
-- name    : GlobalTheory.PELU.spMap_id_complex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:47:23.288484+00:00
-- url     : https://prove2.me/theorems/c6ca871c-3c5a-51de-8441-40f17f20a3ba
-- title:
--   PELU: sp Map id complex
-- statement:
--   The PELU construction uses the sp Map id complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFineModuliAtComplexEmbeddingComplexBaseChange.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFineModuliAtComplexEmbeddingComplexBaseChange.lean#L10-L11

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_2b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtCorrespondOfCartesianStatement
import Definitions.hex_63.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFineModuliAtComplexEmbeddingComplexBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory GlobalTheory.PELU

theorem GlobalTheory.PELU.spMap_id_complex : spMap (RingHom.id ℂ) = 𝟙 (Sp ℂ) := by sorry
