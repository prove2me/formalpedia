-- Prove2me | Theorems.hex_9d.hex_6d.Thm_GlobalTheory_ContraPair_Model_dualIsConj_line_iff
-- name    : GlobalTheory.ContraPair.Model.dualIsConj_line_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:45:16.29509+00:00
-- url     : https://prove2.me/theorems/9d6d49fb-5dd6-586e-ad74-96a19a4eb788
-- title:
--   Model: dual Is Conj line iff
-- statement:
--   The Model construction uses the dual Is Conj line iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L159-L160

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
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.ContraPair.Model.dualIsConj_line_iff (ha : a ≤ 1) (μ : HChar L) : DualIsConj (line ha μ) ↔ (line ha μ).IsCsd := by sorry
