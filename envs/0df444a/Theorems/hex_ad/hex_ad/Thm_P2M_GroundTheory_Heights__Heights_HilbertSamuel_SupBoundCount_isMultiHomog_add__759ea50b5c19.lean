-- Prove2me | Theorems.hex_ad.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_add__759ea50b5c19
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_add__759ea50b5c19
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:58.72616+00:00
-- url     : https://prove2.me/theorems/adad4e47-f4f0-5e21-bff5-395433714c5d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog add  759ea50b5c19: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog add  759ea50b5c19
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog add  759ea50b5c19 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog add  759ea50b5c19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L402-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L402-L408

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_add__759ea50b5c19 {f g : MRing ι} {e : K → ℕ} (hf : IsMultiHomog f e) (hg : IsMultiHomog g e) :
    IsMultiHomog (f + g) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«isMultiHomog_add'» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_add__759ea50b5c19
