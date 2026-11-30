-- Prove2me | Theorems.hex_93.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_sec_eq_span_6d92aaae0ff0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_sec_eq_span_6d92aaae0ff0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:07:46.601542+00:00
-- url     : https://prove2.me/theorems/935a2869-09ac-48d0-88a3-50706cd99e29
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank sec eq span 6d92aaae0ff0: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank sec eq span 6d92aaae0ff0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank sec eq span 6d92aaae0ff0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank sec eq span 6d92aaae0ff0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L17-L25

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_sec_eq_span_6d92aaae0ff0 (o : Type*) [CommRing o] {Ω : Type*} [CommRing Ω] [Algebra o Ω] {ι : Type*}
    (x : ι → Ω) (n : ℕ) : sec o x n = Submodule.span o (Set.range x ^ n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsRank».«sec_eq_span» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_sec_eq_span_6d92aaae0ff0
