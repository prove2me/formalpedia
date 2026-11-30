-- Prove2me | Theorems.hex_72.hex_ae.Thm_V7_Stage2Resume_pathGeometricSumsR1
-- name    : V7.Stage2Resume.pathGeometricSumsR1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:58:17.957187+00:00
-- url     : https://prove2.me/theorems/72aed1d9-474e-486e-8225-1928e0a314f9
-- title:
--   Stage2 Resume: path Geometric Sums R1
-- statement:
--   The two source-level sums, proved independently over the realized radius
--   prefix of each epoch and over the realized scale prefix.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Amortization.lean#L10-L41
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Amortization.lean#L10-L41

import Definitions.hex_28.hex_fd.Def_V7_Proofs_Stage2Resume_Transport
import Definitions.hex_81.hex_3d.Def_V7_Proofs_Stage2Resume_Amortization
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators

theorem V7.Stage2Resume.pathGeometricSumsR1 {eps G Ma R : ℝ}
    (heps : 0 < eps) (hG : 0 < G) (hMa : 0 < Ma) (hR : 0 ≤ R)
    (S : ℕ) (lastRadius : ℕ → ℕ) :
    let Ms : ℕ → ℝ := fun s => (2 : ℝ) ^ s * Ma
    let Dsj : ℕ → ℕ → ℝ := fun s j => (2 : ℝ) ^ j * G / Ms s
    let kappa : ℕ → ℕ → ℝ := fun s j => Ms s * Dsj s j / eps
    ∀ a : ℝ, 0 < a →
      (∀ s ≤ S,
        ∑ j ∈ Finset.range (lastRadius s + 1), (kappa s j) ^ a ≤
          (kappa s (lastRadius s)) ^ a / (1 - (2 : ℝ) ^ (-a))) ∧
      (∑ s ∈ Finset.range (S + 1), (Ms s * R / eps) ^ a ≤
        (Ms S * R / eps) ^ a / (1 - (2 : ℝ) ^ (-a))) := by sorry
