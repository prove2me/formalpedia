-- Prove2me | Theorems.hex_be.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_le_f0d248c16ec7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_le_f0d248c16ec7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:53:36.76674+00:00
-- url     : https://prove2.me/theorems/be23a355-b56a-4f9d-affd-e128dfdb614c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of le f0d248c16ec7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of le f0d248c16ec7
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of le f0d248c16ec7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of le f0d248c16ec7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemSpanOfMemIdealMod.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemSpanOfMemIdealMod.lean#L23-L32

import Mathlib
import Definitions.hex_1c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Hyps
import Definitions.hex_e2.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsTer
import Definitions.hex_cd.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsBis
import Definitions.hex_35.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsAlt
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver cechZc quotPart cechMap)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomogIdeal)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_le_f0d248c16ec7 {A B : Subalgebra S Ω} (h : A ≤ B) {s : Set Ω} {v : Ω}
    (hv : v ∈ Submodule.span A s) : v ∈ Submodule.span B s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_span_of_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_le_f0d248c16ec7
