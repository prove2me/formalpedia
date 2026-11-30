-- Prove2me | Theorems.hex_80.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_mul_b1fab01a21ea
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_mul_b1fab01a21ea
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:28:29.551199+00:00
-- url     : https://prove2.me/theorems/8014691a-efc1-59f2-ab9b-f2b365b09058
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen mul b1fab01a21ea: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen mul b1fab01a21ea
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen mul b1fab01a21ea construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen mul b1fab01a21ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L137-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L137-L147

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_mul_b1fab01a21ea (y : (Σ k, ι k) → Ω) (A B C : HermLine ι) (hCa : C.a = A.a + B.a)
    (hCh : ∀ z, C.h z = A.h z * B.h z) (hA : SmallGen y A) (hB : SmallGen y B) : SmallGen y C := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«smallGen_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_mul_b1fab01a21ea
