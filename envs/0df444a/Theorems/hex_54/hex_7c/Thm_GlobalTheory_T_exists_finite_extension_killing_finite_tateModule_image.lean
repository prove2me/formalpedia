-- Prove2me | Theorems.hex_54.hex_7c.Thm_GlobalTheory_T_exists_finite_extension_killing_finite_tateModule_image
-- name    : GlobalTheory.T.exists_finite_extension_killing_finite_tateModule_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:06:57.850008+00:00
-- url     : https://prove2.me/theorems/547cb28f-6c81-57d5-9873-f8c2f5d1e016
-- title:
--   T: exists finite extension killing finite tate Module image
-- statement:
--   The T construction uses the exists finite extension killing finite tate Module image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtensionKillingFiniteTateModuleImagStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtensionKillingFiniteTateModuleImagStatement.lean#L10-L11

import Mathlib
import Definitions.hex_63.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionKillingFiniteTateModuleImag
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_09.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionKillingFiniteTateModuleImagStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_extension_killing_finite_tateModule_image : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], LocallyOfFiniteType A.hom → ∀ (l : ℕ) [Fact l.Prime] (I : Set (Ω ≃ₐ[K] Ω)), (galTate A l '' I).Finite → ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ ∀ σ ∈ I, (∀ a ∈ L, σ a = a) → galTate A l σ = 1 := by sorry
