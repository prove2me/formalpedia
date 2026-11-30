-- Prove2me | Theorems.hex_7c.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_exists_int_multiple_70c8cc03443a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_exists_int_multiple_70c8cc03443a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:44.502965+00:00
-- url     : https://prove2.me/theorems/7c14b9c7-be7a-5bd0-90fa-18bd4de23743
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank exists int multiple 70c8cc03443a: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank exists int multiple 70c8cc03443a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank exists int multiple 70c8cc03443a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank exists int multiple 70c8cc03443a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L27-L44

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_exists_int_multiple_70c8cc03443a {ι : Type*} (f : MvPolynomial ι ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ p : MvPolynomial ι ℤ, map (Int.castRingHom ℚ) p = (N : ℚ) • f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsRank».«exists_int_multiple» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_exists_int_multiple_70c8cc03443a
