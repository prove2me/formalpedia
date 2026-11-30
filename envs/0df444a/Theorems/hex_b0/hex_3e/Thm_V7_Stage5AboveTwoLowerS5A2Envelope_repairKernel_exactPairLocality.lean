-- Prove2me | Theorems.hex_b0.hex_3e.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_exactPairLocality
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_exactPairLocality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:40:00.962061+00:00
-- url     : https://prove2.me/theorems/b03ef668-68c2-5116-9746-ab1876c5fd34
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair Kernel exact Pair Locality
-- statement:
--   The value-level locality already closed in the prefix upgrades to exact
--   value-gradient observations for the genuine derivative oracle.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Closure.lean#L46-L59
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Closure.lean#L46-L59

import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_exactPairLocality {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
      O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
      O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
      ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
        ((repairKernel p d).smooth chi ell₁).observe x =
          ((repairKernel p d).smooth chi ell₂).observe x := by sorry
