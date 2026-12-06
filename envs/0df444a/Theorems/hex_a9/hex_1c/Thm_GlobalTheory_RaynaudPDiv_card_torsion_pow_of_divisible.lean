-- Prove2me | Theorems.hex_a9.hex_1c.Thm_GlobalTheory_RaynaudPDiv_card_torsion_pow_of_divisible
-- name    : GlobalTheory.RaynaudPDiv.card_torsion_pow_of_divisible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:04:15.437656+00:00
-- url     : https://prove2.me/theorems/a91c226c-1d35-5100-b2d1-6d3d9ad8e23b
-- title:
--   Raynaud PDiv: card torsion pow of divisible
-- statement:
--   The Raynaud PDiv construction uses the card torsion pow of divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPdivGroupForPoint.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPdivGroupForPoint.lean#L20-L46

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTangent
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_90.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisible
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.KernelNoTorsion
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RaynaudPDiv

theorem GlobalTheory.RaynaudPDiv.card_torsion_pow_of_divisible : ∀ (p : ℕ) [Fact p.Prime] (M : Type) [CommGroup M], (∀ y : M, ∃ x : M, x ^ p = y) → Nat.card {x : M // x ^ p = 1} ≠ 0 → ∃ h : ℕ, ∀ n : ℕ, Nat.card {x : M // x ^ p ^ n = 1} = p ^ (n * h) := by sorry
