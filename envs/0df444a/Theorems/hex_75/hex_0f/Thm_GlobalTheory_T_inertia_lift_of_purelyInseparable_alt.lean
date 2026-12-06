-- Prove2me | Theorems.hex_75.hex_0f.Thm_GlobalTheory_T_inertia_lift_of_purelyInseparable_alt
-- name    : GlobalTheory.T.inertia_lift_of_purelyInseparable_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:38:42.378849+00:00
-- url     : https://prove2.me/theorems/750f7295-7803-58e0-a8e2-46575c578c10
-- title:
--   T: inertia lift of purely Inseparable alt
-- statement:
--   The T construction uses the inertia lift of purely Inseparable alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaLiftOfPurelyInseparableStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaLiftOfPurelyInseparableStatement.lean#L10-L11

import Mathlib
import Definitions.hex_75.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaLiftOfPurelyInseparable
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_5e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaLiftOfPurelyInseparableStatement
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap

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

theorem GlobalTheory.T.inertia_lift_of_purelyInseparable_alt : ∀ (K L Ω Ω' : Type) [Field K] [Field L] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra L Ω'] [Algebra K Ω'] (j : Ω →ₐ[K] Ω'), (∀ y : Ω', ∃ (m : ℕ) (x : Ω), 0 < m ∧ y ^ m = j x ∧ ∀ a b : Ω', (a - b) ^ m = a ^ m - b ^ m) → ∀ (V' : ValuationSubring Ω') (σ : Ω ≃ₐ[K] Ω) (σ' : Ω' ≃ₐ[L] Ω'), (∀ x, σ' (j x) = j (σ x)) → σ ∈ inertia K (V'.comap (j : Ω →+* Ω')) → σ' ∈ inertia L V' := by sorry
