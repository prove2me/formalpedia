-- Prove2me | Theorems.hex_8e.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_finrank_map_eq_258651740e66
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_finrank_map_eq_258651740e66
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:46.000576+00:00
-- url     : https://prove2.me/theorems/8e9ecbc9-7354-5cdb-b08a-d81da80c45f5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank finrank map eq 258651740e66: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank finrank map eq 258651740e66
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank finrank map eq 258651740e66 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank finrank map eq 258651740e66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L78-L91

import Mathlib
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsRank
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_finrank_map_eq_258651740e66 {K M N N' : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N'] (V : Submodule K M)
    (f : M →ₗ[K] N) (g : M →ₗ[K] N') (h : ∀ v ∈ V, f v = 0 ↔ g v = 0) :
    Module.finrank K (V.map f) = Module.finrank K (V.map g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsRank».«finrank_map_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_finrank_map_eq_258651740e66
