-- Prove2me | Theorems.hex_50.hex_c5.Thm_GlobalTheory_T_ringAction_finite_etale_abelianVariety_charZero
-- name    : GlobalTheory.T.ringAction_finite_etale_abelianVariety_charZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:36:11.159357+00:00
-- url     : https://prove2.me/theorems/50c5edff-b1ac-58a6-a58d-0ad8ce354e97
-- title:
--   T: ring Action finite etale abelian Variety char Zero
-- statement:
--   The T construction uses the ring Action finite etale abelian Variety char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionFiniteEtaleAbelianVarietyCharZeroStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionFiniteEtaleAbelianVarietyCharZeroStatement.lean#L10-L11

import Mathlib
import Definitions.hex_17.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionFiniteEtaleAbelianVarietyCharZero
import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankEqCardKernelPointsOfEtale
import Definitions.hex_e3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionFiniteEtaleAbelianVarietyCharZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringAction_finite_etale_abelianVariety_charZero : ∀ (E : Type) [Field E] [NumberField E] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (A : Over (Sp k)) [GrpObj A] (act : OAct (𝓞 E) A) (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ b : 𝓞 E, b ≠ 0 → IsFinite (act.act b).left ∧ Etale (act.act b).left ∧ Finite {x : 𝟙_ (Over (Sp k)) ⟶ A // x ≫ act.act b = 1} := by sorry
