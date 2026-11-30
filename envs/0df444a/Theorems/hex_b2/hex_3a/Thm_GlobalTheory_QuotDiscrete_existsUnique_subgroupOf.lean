-- Prove2me | Theorems.hex_b2.hex_3a.Thm_GlobalTheory_QuotDiscrete_existsUnique_subgroupOf
-- name    : GlobalTheory.QuotDiscrete.existsUnique_subgroupOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:22:53.408827+00:00
-- url     : https://prove2.me/theorems/b23a9b67-7cb3-5dc3-9186-6e53eb522514
-- title:
--   Quot Discrete: exists Unique subgroup Of
-- statement:
--   The Quot Discrete construction uses the exists Unique subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/QuotientIntegrationFormulaDiscreteSubgroupLeft.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/QuotientIntegrationFormulaDiscreteSubgroupLeft.lean#L46-L59

import Mathlib
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre
open scoped ENNReal
open GlobalTheory GlobalTheory.QuotDiscrete
open MeasureTheory
open scoped ENNReal

theorem GlobalTheory.QuotDiscrete.existsUnique_subgroupOf {G : Type} [Group G] {Γ H : Subgroup G} (hΓ : Γ ≤ H) {F : Set G}
    (hF : ∀ x : G, ∃! γ : Γ, γ • x ∈ F) (g : G) (h : H) :
    ∃! γ : Γ.subgroupOf H, γ • h ∈ {h : H | (h : G) * g ∈ F} := by sorry
