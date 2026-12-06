-- Prove2me | Theorems.hex_d1.hex_18.Thm_GlobalTheory_T_abelianVariety_sepClosed_point_divisible
-- name    : GlobalTheory.T.abelianVariety_sepClosed_point_divisible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:06.225775+00:00
-- url     : https://prove2.me/theorems/d118a5f0-a5ac-5762-9cd2-89b646be2426
-- title:
--   T: abelian Variety sep Closed point divisible
-- statement:
--   The T construction uses the abelian Variety sep Closed point divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietySepClosedPointDivisibleStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietySepClosedPointDivisibleStatement.lean#L11-L12

import Mathlib
import Definitions.hex_49.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietySepClosedPointDivisible
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_4f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietySepClosedPointDivisibleStatement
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

theorem GlobalTheory.T.abelianVariety_sepClosed_point_divisible : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → ∀ n : ℕ, (n : K) ≠ 0 → ∀ x : ptOver K Ω ⟶ A, ∃ y, y ^ n = x := by sorry
