-- Prove2me | Theorems.hex_bd.hex_97.Thm_GlobalTheory_TameWild_sub_one_lt_one_of_pow
-- name    : GlobalTheory.TameWild.sub_one_lt_one_of_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:40:14.084791+00:00
-- url     : https://prove2.me/theorems/bd97f82a-1c07-5485-a919-6231d35e7230
-- title:
--   Tame Wild: sub one lt one of pow
-- statement:
--   The Tame Wild construction uses the sub one lt one of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaWildOfTrivialTameCharacters.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaWildOfTrivialTameCharacters.lean#L8-L33

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_85.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaWildOfTrivialTameCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting
open GlobalTheory GlobalTheory.TameWild

theorem GlobalTheory.TameWild.sub_one_lt_one_of_pow {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {g : ℕ} [hg : Fact g.Prime]
    (hvg : A.valuation (g : Ω) < 1) {z : Ω} (a : ℕ) (hz : A.valuation (z ^ (g ^ a) - 1) < 1) :
    A.valuation (z - 1) < 1 := by sorry
