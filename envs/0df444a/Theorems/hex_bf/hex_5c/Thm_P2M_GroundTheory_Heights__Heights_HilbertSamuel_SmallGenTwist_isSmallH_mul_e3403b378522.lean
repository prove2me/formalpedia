-- Prove2me | Theorems.hex_bf.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_isSmallH_mul_e3403b378522
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_isSmallH_mul_e3403b378522
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:18.131918+00:00
-- url     : https://prove2.me/theorems/bf5c751f-9f86-53c1-b701-bba8ec4b9564
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist is Small H mul e3403b378522: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist is Small H mul e3403b378522
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist is Small H mul e3403b378522 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist is Small H mul e3403b378522 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L76-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L76-L135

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_isSmallH_mul_e3403b378522 (y : (Σ k, ι k) → Ω) (A B C : HermLine ι) (hCa : ∀ k, C.a k = A.a k + B.a k)
    (hCh : ∀ z, C.h z = A.h z * B.h z) {s t : Ω} (hs : s ∈ chartLat y A.a 1) (ht : t ∈ chartLat y B.a 1)
    (hbs : IsSmallH (mCoordIdeal y) y A 1 s) (hbt : IsSmallH (mCoordIdeal y) y B 1 t) :
    IsSmallH (mCoordIdeal y) y C 1 (s * t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«isSmallH_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_isSmallH_mul_e3403b378522
