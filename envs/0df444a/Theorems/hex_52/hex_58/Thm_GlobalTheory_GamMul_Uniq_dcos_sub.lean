-- Prove2me | Theorems.hex_52.hex_58.Thm_GlobalTheory_GamMul_Uniq_dcos_sub
-- name    : GlobalTheory.GamMul.Uniq.dcos_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:24.489425+00:00
-- url     : https://prove2.me/theorems/5258be50-44fa-5f4d-93e4-27195190a2c3
-- title:
--   Uniq: dcos sub
-- statement:
--   The Uniq construction uses the dcos sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L105-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L105-L116

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.GamMul.Uniq.dcos_sub {N P : Subgroup G} {x y g : G} (hx : g ∈ dcos N P x) (hy : g ∈ dcos N P y) :
    dcos N P x ⊆ dcos N P y := by sorry
