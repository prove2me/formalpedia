-- Prove2me | Theorems.hex_a3.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_smoothOn_potOf_65646e8507dd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_smoothOn_potOf_65646e8507dd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:17:47.490642+00:00
-- url     : https://prove2.me/theorems/a314ccfc-f6aa-5ca0-888c-33930fa2126e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge smooth On pot Of 65646e8507dd: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge smooth On pot Of 65646e8507dd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge smooth On pot Of 65646e8507dd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge smooth On pot Of 65646e8507dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L37-L39

import Mathlib
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Theorems.hex_3d.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_smoothOn_potOf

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_smoothOn_potOf_65646e8507dd (R : AnRes P J e) {L : HermLine ι} (hL : IsSmoothHerm L) (x : R.X) :
    R.A.SmoothOn ((potOf R L).U x) ((potOf R L).φ x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«smoothOn_potOf» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_smoothOn_potOf_65646e8507dd
