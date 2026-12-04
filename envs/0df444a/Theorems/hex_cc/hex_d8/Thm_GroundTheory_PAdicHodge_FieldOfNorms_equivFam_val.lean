-- Prove2me | Theorems.hex_cc.hex_d8.Thm_GroundTheory_PAdicHodge_FieldOfNorms_equivFam_val
-- name    : GroundTheory.PAdicHodge.FieldOfNorms.equivFam_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:02:56.598762+00:00
-- url     : https://prove2.me/theorems/ccd82299-d383-51ff-9617-be159f57d01d
-- title:
--   Field Of Norms: equiv Fam val
-- statement:
--   The Field Of Norms construction uses the equiv Fam val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNorms.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNorms.lean#L63-L64

import Mathlib
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Definitions.hex_52.hex_92.Def_GroundTheory_PAdicHodge_FieldOfNorms
import Theorems.hex_cb.hex_b4.Thm_GroundTheory_PAdicHodge_APFData_isTowerFor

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
  [hsapf : Fact (IsStrictlyAPF K Ω L)] [hinf : Fact (¬ FiniteDimensional K L)]
open GroundTheory.PAdicHodge.FieldOfNorms

theorem GroundTheory.PAdicHodge.FieldOfNorms.equivFam_val (x : FieldOfNorms K Ω L) (n : ℕ) :
    (equivFam K Ω L x).1 n = x.1 (isTowerFor.finSub n) := by sorry
