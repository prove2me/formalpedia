-- Prove2me | Theorems.hex_b0.hex_bc.Thm_GlobalTheory_ContraPair_Model_paired_line_iff
-- name    : GlobalTheory.ContraPair.Model.paired_line_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:41:35.402803+00:00
-- url     : https://prove2.me/theorems/b0bcc991-4bc0-5f1f-8f00-9b6215b01c46
-- title:
--   Model: paired line iff
-- statement:
--   The Model construction uses the paired line iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L41-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L41-L75

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.ContraPair.Model.paired_line_iff (ha : a ≤ 1) (χ χ' : HChar E) (s : Op E a → Op E a) :
    Paired (line ha χ) (line ha χ') s ↔ (∀ k, sc χ (.fin k) * sc χ' (s (.fin k)) = 1) ∧
      (∀ k, sc χ (.cpt k) * sc χ' (s (.cpt k)) = 1) ∧ ∀ X, sc χ (.lie X) + sc χ' (s (.lie X)) = 0 := by sorry
