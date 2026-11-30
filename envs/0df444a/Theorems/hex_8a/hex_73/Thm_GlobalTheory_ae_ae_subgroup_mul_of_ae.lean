-- Prove2me | Theorems.hex_8a.hex_73.Thm_GlobalTheory_ae_ae_subgroup_mul_of_ae
-- name    : GlobalTheory.ae_ae_subgroup_mul_of_ae
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:34.718977+00:00
-- url     : https://prove2.me/theorems/8a73e2ab-afe4-4f25-86c5-d80c21a773b3
-- title:
--   Global Theory: ae ae subgroup mul of ae
-- statement:
--   The Global Theory construction uses the ae ae subgroup mul of ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSubgroupMeasureConst.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSubgroupMeasureConst.lean#L7-L24

import Mathlib
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory

theorem GlobalTheory.ae_ae_subgroup_mul_of_ae {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (H : Subgroup G) (ν : Measure H)
    [SFinite ν] {P : G → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ g ∂μ, ∀ᵐ p : H ∂ν, P ((p : G) * g) := by sorry
