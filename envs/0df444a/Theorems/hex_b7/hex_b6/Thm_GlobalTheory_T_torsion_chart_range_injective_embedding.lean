-- Prove2me | Theorems.hex_b7.hex_b6.Thm_GlobalTheory_T_torsion_chart_range_injective_embedding
-- name    : GlobalTheory.T.torsion_chart_range_injective_embedding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:39:56.134312+00:00
-- url     : https://prove2.me/theorems/b7b60cc2-f786-5401-ba7c-bad074c7c161
-- title:
--   T: torsion chart range injective embedding
-- statement:
--   The T construction uses the torsion chart range injective embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionChartRangeInjectiveEmbeddingStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionChartRangeInjectiveEmbeddingStatement.lean#L18-L19

import Mathlib
import Definitions.hex_3d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartRangeInjectiveEmbedding
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMapComp
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_6b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartRangeInjectiveEmbeddingStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.T.torsion_chart_range_injective_embedding : ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSeparated G.hom → ∀ (N : ℕ) (q : PrimeSpectrum R) (c : PreChart G N q) (B : Type) [CommRing B] [IsDomain B] [Algebra R B], IsUnit (algebraMap R B c.r) → ∀ (em : B →ₐ[R] K), Function.Injective em → ∀ z : Tors G N B, Set.range (torsMap em z).1.left ⊆ c.W → Set.range z.1.left ⊆ c.W := by sorry
