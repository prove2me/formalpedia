-- Prove2me | Theorems.hex_7a.hex_93.Thm_GlobalTheory_PairingLawZeroCounterexample_exists_twoTorsion_weil_degenerate
-- name    : GlobalTheory.PairingLawZeroCounterexample.exists_twoTorsion_weil_degenerate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:14:37.32676+00:00
-- url     : https://prove2.me/theorems/7a938853-652f-5fc1-9b82-380e7480a0af
-- title:
--   Pairing Law Zero Counterexample: exists two Torsion weil degenerate
-- statement:
--   The Pairing Law Zero Counterexample construction uses the exists two Torsion weil degenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/ExistsTwoTorsionWeilDegenerate.lean#L140-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/ExistsTwoTorsionWeilDegenerate.lean#L140-L163

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsOfCubeBundleGenerator
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PairingLawZeroCounterexample
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw

theorem GlobalTheory.PairingLawZeroCounterexample.exists_twoTorsion_weil_degenerate :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (P : PolAV (Spec (CommRingCat.of K)))
      (x : baseOver (Spec (CommRingCat.of K)) ⟶ P.A),
      x ^ 2 = 1 ∧ (∀ y : baseOver _ ⟶ P.A, y ^ 2 = 1 → WeilIs P.A P.L ((2 : ℕ) : ℤ) x y 1) ∧ x ≠ 1 := by sorry
