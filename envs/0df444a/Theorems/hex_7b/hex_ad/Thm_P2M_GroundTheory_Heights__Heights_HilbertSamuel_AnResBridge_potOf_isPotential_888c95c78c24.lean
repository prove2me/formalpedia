-- Prove2me | Theorems.hex_7b.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_potOf_isPotential_888c95c78c24
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_potOf_isPotential_888c95c78c24
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:17:48.606133+00:00
-- url     : https://prove2.me/theorems/7badfd94-39ae-54e5-9ce3-5faff78b32a5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge pot Of is Potential 888c95c78c24: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge pot Of is Potential 888c95c78c24
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge pot Of is Potential 888c95c78c24 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge pot Of is Potential 888c95c78c24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridge.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridge.lean#L53-L55

import Mathlib
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_e9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeIntegrable
import Definitions.hex_fa.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Theorems.hex_43.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_isPotential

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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_potOf_isPotential_888c95c78c24 (R : AnRes P J e) (L : HermLine ι) (hL : IsSmoothHerm L) :
    IsPotential R.A (potOf R L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«potOf_isPotential» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_potOf_isPotential_888c95c78c24
