-- Prove2me | Theorems.hex_54.hex_59.Thm_GlobalTheory_TorusRM_KerTriv_exp_swap
-- name    : GlobalTheory.TorusRM.KerTriv.exp_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:38:01.124622+00:00
-- url     : https://prove2.me/theorems/5459f817-9802-5d5b-a0fb-7f7f3b7a837e
-- title:
--   Ker Triv: exp swap
-- statement:
--   The Ker Triv construction uses the exp swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundlePullbackTrivialOfImFormInt.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundlePullbackTrivialOfImFormInt.lean#L23-L32

import Mathlib
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierTrivialization
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_21.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePullbackTrivialOfImFormInt
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
open GlobalTheory GlobalTheory.TorusRM GlobalTheory.TorusRM.KerTriv
open GlobalTheory.TorusRM.TransFrame

theorem GlobalTheory.TorusRM.KerTriv.exp_swap {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian) (w l : Fin g → ℂ) (n : ℤ)
    (hn : (w ⬝ᵥ Hm *ᵥ star l).im = n) :
    Complex.exp (Real.pi * (l ⬝ᵥ Hm *ᵥ star w)) = Complex.exp (Real.pi * (w ⬝ᵥ Hm *ᵥ star l)) := by sorry
