-- Prove2me | Theorems.hex_90.hex_38.Thm_GlobalTheory_T_exists_compatible_primitiveRoots_through
-- name    : GlobalTheory.T.exists_compatible_primitiveRoots_through
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:02:28.958486+00:00
-- url     : https://prove2.me/theorems/9038911c-6276-5279-a4ca-acae1f70841b
-- title:
--   T: exists compatible primitive Roots through
-- statement:
--   The T construction uses the exists compatible primitive Roots through property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatiblePrimitiveRootsThroughStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatiblePrimitiveRootsThroughStatement.lean#L17-L18

import Mathlib
import Definitions.hex_6e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatiblePrimitiveRootsThrough
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_25.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLevelPointsOfLattice
import Definitions.hex_76.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelOKOfIsPullDeg
import Definitions.hex_22.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegCompOfInjective
import Definitions.hex_68.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatiblePrimitiveRootsThroughStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_compatible_primitiveRoots_through : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (A : ℕ) (ω : K), 0 < A → IsPrimitiveRoot ω A → ∃ ζ : ℕ → Kˣ, (∀ n, 0 < n → IsPrimitiveRoot (ζ n) n) ∧ (∀ n m, 0 < n → 0 < m → ζ (n * m) ^ m = ζ n) ∧ (ζ A : K) = ω := by sorry
