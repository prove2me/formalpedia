-- Prove2me | Theorems.hex_68.hex_ef.Thm_GlobalTheory_T_fundamental_domain_subgroup_measure_const
-- name    : GlobalTheory.T.fundamental_domain_subgroup_measure_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:26:03.921018+00:00
-- url     : https://prove2.me/theorems/68ef9e87-982d-4d85-b103-6068a8371d93
-- title:
--   T: fundamental domain subgroup measure const
-- statement:
--   The T construction uses the fundamental domain subgroup measure const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSubgroupMeasureConstStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSubgroupMeasureConstStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
import Mathlib
import Definitions.hex_52.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fundamental_domain_subgroup_measure_const : ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (H : Subgroup G) (ν : Measure H) [SFinite ν] (Γ : Subgroup G) [Countable Γ], Γ ≤ H → (∀ γ ∈ Γ.subgroupOf H, MeasurePreserving (fun p : H => γ * p) ν ν) → ∀ 𝓓 : Set G, IsFundamentalDomain Γ 𝓓 μ → ∀ E : Set H, IsFundamentalDomain (Γ.subgroupOf H) E ν → ∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓} = ν E := by sorry
