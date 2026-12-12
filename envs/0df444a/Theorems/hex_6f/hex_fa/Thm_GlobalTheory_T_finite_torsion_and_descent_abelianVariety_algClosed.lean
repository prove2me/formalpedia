-- Prove2me | Theorems.hex_6f.hex_fa.Thm_GlobalTheory_T_finite_torsion_and_descent_abelianVariety_algClosed
-- name    : GlobalTheory.T.finite_torsion_and_descent_abelianVariety_algClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:34:47.813698+00:00
-- url     : https://prove2.me/theorems/6ffa305c-be28-5215-800b-f297f7252545
-- title:
--   T: finite torsion and descent abelian Variety alg Closed
-- statement:
--   The T construction uses the finite torsion and descent abelian Variety alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTorsionAndDescentAbelianVarietyAlgClosedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTorsionAndDescentAbelianVarietyAlgClosedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTorsionAndDescentAbelianVarietyAlgClosed
import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_60.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTorsionAndDescentAbelianVarietyAlgClosedStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_torsion_and_descent_abelianVariety_algClosed : ∀ (k : Type) [Field k] [IsAlgClosed k] (A : Over (Sp k)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → ∀ (n : ℕ), (n : k) ≠ 0 → Finite {g : 𝟙_ (Over (Sp k)) ⟶ A // g ^ n = 1} ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (x : Sp κ ⟶ Sp k) (g : Over.mk x ⟶ A), g ^ n = 1 → ∃ g₀ : 𝟙_ (Over (Sp k)) ⟶ A, g₀ ^ n = 1 ∧ g = toUnit (Over.mk x) ≫ g₀ := by sorry
