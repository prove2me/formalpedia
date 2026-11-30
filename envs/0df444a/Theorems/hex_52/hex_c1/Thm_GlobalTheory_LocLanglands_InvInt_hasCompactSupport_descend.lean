-- Prove2me | Theorems.hex_52.hex_c1.Thm_GlobalTheory_LocLanglands_InvInt_hasCompactSupport_descend
-- name    : GlobalTheory.LocLanglands.InvInt.hasCompactSupport_descend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:38:27.937197+00:00
-- url     : https://prove2.me/theorems/52c1bf37-7ab9-5cd4-8faf-67ea71bfe7a6
-- title:
--   Inv Int: has Compact Support descend
-- statement:
--   The Inv Int construction uses the has Compact Support descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasCompactSupportDescend.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasCompactSupportDescend.lean#L59-L70

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_ec.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientInvariantMeasureExistsUniqueUnimodular
import Definitions.hex_8f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarIsMulRightInvariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped Pointwise
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.InvInt
variable {G : Type} [Group G] (H : Subgroup G)
variable {H}
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.LocLanglands.InvInt.hasCompactSupport_descend [T2Space (G ⧸ H)] {f : G → ℂ} (hf : ∀ u ∈ H, ∀ g, f (u * g) = f g)
    {C : Set G} (hC : IsCompact C) (hs : ∀ g, f g ≠ 0 → ∃ u ∈ H, ∃ c ∈ C, g = u * c) :
    HasCompactSupport (descend H f) := by sorry
