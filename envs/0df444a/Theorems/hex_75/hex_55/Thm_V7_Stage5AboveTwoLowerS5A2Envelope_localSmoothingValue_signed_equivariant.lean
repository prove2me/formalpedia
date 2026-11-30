-- Prove2me | Theorems.hex_75.hex_55.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_localSmoothingValue_signed_equivariant
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.localSmoothingValue_signed_equivariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:07:01.841832+00:00
-- url     : https://prove2.me/theorems/755571dd-b906-4796-981c-8762e550530b
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: local Smoothing Value signed equivariant
-- statement:
--   Exact change of variables in the literal infimum.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L51-L68
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L51-L68

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.localSmoothingValue_signed_equivariant {p r theta chi : ℝ}
    (hp : 2 < p) (hr : r ≠ 0) (kernel : SmoothingKernelData p d)
    (hphi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) {Q Qdual : Point d → Point d}
    (hsym : SignedLpSymmetry p Q Qdual) (x : Point d) :
    localSmoothingValue kernel chi (fun z ↦ ell (Q z)) x =
      localSmoothingValue kernel chi ell (Q x) := by sorry
