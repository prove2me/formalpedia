-- Prove2me | Theorems.hex_62.hex_5e.Thm_GlobalTheory_T_real_embeddings_linearly_independent
-- name    : GlobalTheory.T.real_embeddings_linearly_independent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:17:56.572178+00:00
-- url     : https://prove2.me/theorems/625e0f8c-f6c9-5e75-b90c-22418a988853
-- title:
--   T: real embeddings linearly independent
-- statement:
--   The T construction uses the real embeddings linearly independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealEmbeddingsLinearlyIndependentStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealEmbeddingsLinearlyIndependentStatement.lean#L11-L13

import Mathlib
import Definitions.hex_14.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealEmbeddingsLinearlyIndependent
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_84.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealEmbeddingsLinearlyIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.real_embeddings_linearly_independent : ∀ (F : Type) [Field F] [NumberField F] (a : (F →+* ℝ) → ℝ),
    (∀ x : 𝓞 F, ∑ τ, a τ * τ (x : F) = 0) → a = 0 := by sorry
