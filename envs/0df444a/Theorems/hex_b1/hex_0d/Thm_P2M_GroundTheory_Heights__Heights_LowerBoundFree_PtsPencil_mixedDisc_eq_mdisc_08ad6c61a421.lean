-- Prove2me | Theorems.hex_b1.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixedDisc_eq_mdisc_08ad6c61a421
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixedDisc_eq_mdisc_08ad6c61a421
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:31.202483+00:00
-- url     : https://prove2.me/theorems/b10d3d6d-e0a2-4b85-a35c-db305e86de9e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil mixed Disc eq mdisc 08ad6c61a421: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil mixed Disc eq mdisc 08ad6c61a421
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil mixed Disc eq mdisc 08ad6c61a421 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil mixed Disc eq mdisc 08ad6c61a421 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L94-L95

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixedDisc_eq_mdisc_08ad6c61a421 {D : ℕ} (A : Fin D → Matrix (Fin D) (Fin D) ℂ) :
    mixedDisc A = ReciprocityTheory.AnForm.mdisc A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsPencil».«mixedDisc_eq_mdisc» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixedDisc_eq_mdisc_08ad6c61a421
