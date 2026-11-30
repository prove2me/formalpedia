-- Prove2me | Theorems.hex_d4.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_zcomb_2c2575cb523a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_zcomb_2c2575cb523a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:23:30.600054+00:00
-- url     : https://prove2.me/theorems/d4d3d7e7-f34d-51fb-b424-9db90c063656
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen zcomb 2c2575cb523a: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen zcomb 2c2575cb523a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen zcomb 2c2575cb523a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen zcomb 2c2575cb523a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L216-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L216-L238

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenTwist
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_zcomb_2c2575cb523a (y : (Σ k, ι k) → Ω) (L : HermLine ι) (hL : SmallGen y L) (q p : ℕ) :
    SmallGen y (HermLine.zcomb L (fsH ι) q p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«smallGen_zcomb» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_zcomb_2c2575cb523a
