-- Prove2me | Theorems.hex_87.hex_1b.Thm_GroundTheory_PAdicHodge_map_absUpper
-- name    : GroundTheory.PAdicHodge.map_absUpper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:25:11.253888+00:00
-- url     : https://prove2.me/theorems/871bc0b1-46db-5d2b-9be3-8268bde1583a
-- title:
--   PAdic Hodge: map abs Upper
-- statement:
--   The PAdic Hodge construction uses the map abs Upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L55-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L55-L92

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {K Ω}
variable [IsGalois K Ω]

theorem GroundTheory.PAdicHodge.map_absUpper (M : FiniteGaloisIntermediateField K Ω) (u : ℝ) :
    (absUpper K Ω u).map (AlgEquiv.restrictNormalHom (M : IntermediateField K Ω)) =
      upperRamificationGroup K (M : IntermediateField K Ω) u := by sorry
