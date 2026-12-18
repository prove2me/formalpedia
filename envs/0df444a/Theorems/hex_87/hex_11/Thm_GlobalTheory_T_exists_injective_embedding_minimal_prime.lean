-- Prove2me | Theorems.hex_87.hex_11.Thm_GlobalTheory_T_exists_injective_embedding_minimal_prime
-- name    : GlobalTheory.T.exists_injective_embedding_minimal_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:38:52.960986+00:00
-- url     : https://prove2.me/theorems/8711df7a-d9d0-5c34-a330-cb520540534f
-- title:
--   T: exists injective embedding minimal prime
-- statement:
--   The T construction uses the exists injective embedding minimal prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectiveEmbeddingMinimalPrimeStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectiveEmbeddingMinimalPrimeStatement.lean#L18-L19

import Mathlib
import Definitions.hex_2a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveEmbeddingMinimalPrime
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMapComp
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_75.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveEmbeddingMinimalPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_injective_embedding_minimal_prime : ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K] [Algebra R K] [IsFractionRing R K] (D : Type) [CommRing D] [Algebra R D] [Module.Flat R D] [Algebra.IsAlgebraic R D] (P : Ideal D), P ∈ minimalPrimes D → ∃ em : D ⧸ P →ₐ[R] K, Function.Injective em := by sorry
