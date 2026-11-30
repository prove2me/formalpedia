-- Prove2me | Theorems.hex_4a.hex_fc.Thm_GlobalTheory_Glob_IntegralWittCoefficients_Model_exists_ok
-- name    : GlobalTheory.Glob.IntegralWittCoefficients.Model.exists_ok
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:30:19.027664+00:00
-- url     : https://prove2.me/theorems/4afc0fd2-2687-569f-84b5-85a79de6ec4c
-- title:
--   Model: exists ok
-- statement:
--   The Model construction uses the exists ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyLiftObj.lean#L82-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyLiftObj.lean#L82-L109

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_0a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyLiftObj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.Glob.IntegralWittCoefficients.Model
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric

theorem GlobalTheory.Glob.IntegralWittCoefficients.Model.exists_ok (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ g : G1 p, g.Ok ∧ ModelOverW g.lam g.abelian₂ g.C ∧ g.W = ⟨0, 0, 0, -1, 0⟩ ∧ g2 g.abelian₂ = 4 ∧ g3 g.abelian₂ = 0 ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ∈ g.abelian₂ ↔ ∃ m n : ℤ, (m : ℂ) + n * Complex.I = c * z := by sorry
