-- Prove2me | Theorems.hex_cd.hex_56.Thm_GlobalTheory_quasiMeasurePreserving_subgroup_mul
-- name    : GlobalTheory.quasiMeasurePreserving_subgroup_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:45.577349+00:00
-- url     : https://prove2.me/theorems/cd566f6f-b931-4a32-9da3-e50ef99be7c5
-- title:
--   Global Theory: quasi Measure Preserving subgroup mul
-- statement:
--   The Global Theory construction uses the quasi Measure Preserving subgroup mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainIndependentIntegral.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainIndependentIntegral.lean#L11-L19

import Mathlib
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem GlobalTheory.quasiMeasurePreserving_subgroup_mul (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (H : Subgroup G) (ν : Measure H) [SFinite ν] :
    Measure.QuasiMeasurePreserving (fun z : H × G => (z.1 : G) * z.2) (ν.prod μ) μ := by sorry
