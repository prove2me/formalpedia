-- Prove2me | Theorems.hex_6f.hex_b4.Thm_GlobalTheory_AnisoSize_house_le
-- name    : GlobalTheory.AnisoSize.house_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:13:05.620868+00:00
-- url     : https://prove2.me/theorems/6fb4d37d-d343-40da-a9ff-c8dc209f7574
-- title:
--   Aniso Size: house le
-- statement:
--   The Aniso Size construction uses the house le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/AnisotropicFiniteLengthsOfShortLatticeVector.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/AnisotropicFiniteLengthsOfShortLatticeVector.lean#L18-L19

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLieDataCircle
import Definitions.hex_60.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsIntMulIsIntegralOfTrace_d66162b46f1d0309
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroMemFractionalIdealNormSqLe
import Definitions.hex_b1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AnisotropicFiniteLengthsOfShortLatticeVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmoothForms NumberField Matrix Module Submodule
open scoped ContDiff Topology nonZeroDivisors
open GlobalTheory GlobalTheory.AnisoSize
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.AnisoSize.house_le {a : E} {T : ℝ} (hT : 0 ≤ T) (h : ∀ φ : E →+* ℂ, ‖φ a‖ ≤ T) : house a ≤ T := by sorry
