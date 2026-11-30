-- Prove2me | Theorems.hex_c0.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_mem_map_coordIdeal_iff_4873d66b205c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_mem_map_coordIdeal_iff_4873d66b205c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:46.398822+00:00
-- url     : https://prove2.me/theorems/c0028c17-ea9a-5d8c-8e22-5e6e07e3df6e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank mem map coord Ideal iff 4873d66b205c: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank mem map coord Ideal iff 4873d66b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank mem map coord Ideal iff 4873d66b205c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank mem map coord Ideal iff 4873d66b205c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L48-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L48-L76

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_mem_map_coordIdeal_iff_4873d66b205c [Fintype J] (x : J → Ω) {n : ℕ} {f : MvPolynomial J ℚ}
    (hf : f.IsHomogeneous n) :
    f ∈ (coordIdeal ℤ x).map (MvPolynomial.map (Int.castRingHom ℚ)) ↔ aeval x f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsRank».«mem_map_coordIdeal_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_mem_map_coordIdeal_iff_4873d66b205c
