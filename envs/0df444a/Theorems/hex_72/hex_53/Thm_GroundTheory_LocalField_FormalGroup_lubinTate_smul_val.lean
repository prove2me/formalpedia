-- Prove2me | Theorems.hex_72.hex_53.Thm_GroundTheory_LocalField_FormalGroup_lubinTate_smul_val
-- name    : GroundTheory.LocalField.FormalGroup.lubinTate_smul_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:25:47.05713+00:00
-- url     : https://prove2.me/theorems/72535b88-a822-5812-b44f-a20e21a9d690
-- title:
--   Formal Group: lubin Tate smul val
-- statement:
--   The Formal Group construction uses the lubin Tate smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePoints.lean#L579-L581
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePoints.lean#L579-L581

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MvPowerSeries Topology Filter
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π} {f g : PowerSeries 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.lubinTate_smul_val (hf : IsLubinTateSeries π f) (a : 𝒪[K])
    (x : IdealPoint Ω (lubinTateFormalGroup hπ hf)) :
    (a • x).val = psEval (lubinTateHom hπ hf hf a).toPowerSeries fun _ => x.val := by sorry
