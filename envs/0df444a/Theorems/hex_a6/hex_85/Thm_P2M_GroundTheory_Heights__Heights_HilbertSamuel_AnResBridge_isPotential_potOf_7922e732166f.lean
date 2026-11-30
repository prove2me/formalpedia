-- Prove2me | Theorems.hex_a6.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_isPotential_potOf_7922e732166f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_isPotential_potOf_7922e732166f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:41:50.902377+00:00
-- url     : https://prove2.me/theorems/a6856eb6-a319-56db-92b8-b642bd89758b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge is Potential pot Of 7922e732166f: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge is Potential pot Of 7922e732166f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge is Potential pot Of 7922e732166f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge is Potential pot Of 7922e732166f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L52-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L52-L123

import Mathlib
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial ReciprocityTheory.AnForm.M Filter Topology MeasureTheory
open scoped ContDiff
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_isPotential_potOf_7922e732166f (R : AnRes P J e) {L : HermLine ι} (hL : IsSmoothHerm L) :
    IsPotential R.A (potOf R L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«isPotential_potOf» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_isPotential_potOf_7922e732166f
