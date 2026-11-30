-- Prove2me | Theorems.hex_d2.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_form_of_mem_9d35b16045dc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_form_of_mem_9d35b16045dc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:25.889499+00:00
-- url     : https://prove2.me/theorems/d277d914-ff7e-5a97-b943-2a19dfd833f4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count exists form of mem 9d35b16045dc: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count exists form of mem 9d35b16045dc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count exists form of mem 9d35b16045dc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count exists form of mem 9d35b16045dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L410-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L410-L423

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_form_of_mem_9d35b16045dc (y : (Σ k, ι k) → Ω) (e : K → ℕ) {s : Ω}
    (hs : s ∈ Submodule.span ℤ {s | ∃ g : MRing ι, IsMultiHomog g e ∧ aeval y g = s}) :
    ∃ g : MRing ι, IsMultiHomog g e ∧ aeval y g = s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«exists_form_of_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_form_of_mem_9d35b16045dc
