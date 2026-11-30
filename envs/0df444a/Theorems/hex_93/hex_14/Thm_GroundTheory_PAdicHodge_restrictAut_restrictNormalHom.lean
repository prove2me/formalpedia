-- Prove2me | Theorems.hex_93.hex_14.Thm_GroundTheory_PAdicHodge_restrictAut_restrictNormalHom
-- name    : GroundTheory.PAdicHodge.restrictAut_restrictNormalHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:25:13.49043+00:00
-- url     : https://prove2.me/theorems/9314e65a-4955-59d3-9b66-71a8ccbc745f
-- title:
--   PAdic Hodge: restrict Aut restrict Normal Hom
-- statement:
--   The PAdic Hodge construction uses the restrict Aut restrict Normal Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L38-L42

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
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel Ω]
  [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]

theorem GroundTheory.PAdicHodge.restrictAut_restrictNormalHom {M M' : IntermediateField K Ω} [Normal K M] [Normal K M']
    (h : M ≤ M') (σ : Gal(Ω/K)) :
    restrictAut h (AlgEquiv.restrictNormalHom M' σ) = AlgEquiv.restrictNormalHom M σ := by sorry
