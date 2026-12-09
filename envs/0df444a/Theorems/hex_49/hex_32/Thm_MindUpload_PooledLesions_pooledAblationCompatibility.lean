-- Prove2me | Theorems.hex_49.hex_32.Thm_MindUpload_PooledLesions_pooledAblationCompatibility
-- name    : MindUpload.PooledLesions.pooledAblationCompatibility
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T08:35:13.308212+00:00
-- url     : https://prove2.me/theorems/4932ae21-8163-5fea-ae8c-c45c4a2fff05
-- title:
--   Exact compatibility of a three-way ablation with paired scores and pooled singles
-- statement:
--   A validation benchmark removes subsets of three components from a model and records a nonnegative integer loss increase $v$ with $v(\varnothing)=0$. Assume $v$ is monotone and submodular: removing more components never decreases the loss increase, and each additional removal has a weakly smaller incremental effect after more other components have already been removed. The checks are deterministic and use a common score scale.
--
--   Let $x=v(\{1,2\})$, $y=v(\{1,3\})$, $z=v(\{2,3\})$, and let $s=v(\{1\})+v(\{2\})+v(\{3\})$. The singleton scores are not available individually. For any proposed three-way score $t$, set
--   $$L_1=t-z,\quad L_2=t-y,\quad L_3=t-x,$$
--   $$U_1=\min(x,y,x+y-t,s-z),\quad
--   U_2=\min(x,z,x+z-t,s-y),\quad
--   U_3=\min(y,z,y+z-t,s-x).$$
--   Prove that a compatible score table with $v(\{1,2,3\})=t$ exists if and only if
--   $$
--   t\ge\max(x,y,z),\qquad
--   L_i\le U_i\quad(i=1,2,3),\qquad
--   L_1+L_2+L_3\le s\le U_1+U_2+U_3.
--   $$
--
--   For example, if $x=y=z=5$ and $s=9$, the compatible three-way scores are exactly $5,6,7$. A failing test falsifies this class of diminishing-return models under the stated assumptions; a passing test does not establish diminishing returns in the actual system. This is an idealized model of held-out perturbations motivated by the cited validation guide. It does not assume that biological ablations are monotone or submodular, and does not cover sampling noise or measurement error.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Int.Basic

namespace MindUpload.PooledLesions

def Upper (s t x y z : ℤ) : ℤ :=
  min (min x y) (min (x + y - t) (s - z))

def Downward (a b c x y z t : ℤ) : Prop :=
  (0 ≤ a ∧ a ≤ x ∧ a ≤ y) ∧
  (0 ≤ b ∧ b ≤ x ∧ b ≤ z) ∧
  (0 ≤ c ∧ c ≤ y ∧ c ≤ z) ∧
  (x ≤ t ∧ y ≤ t ∧ z ≤ t) ∧
  (x ≤ a+b ∧ y ≤ a+c ∧ z ≤ b+c) ∧
  (t+a ≤ x+y ∧ t+b ≤ x+z ∧ t+c ≤ y+z)

end MindUpload.PooledLesions

namespace MindUpload.PooledLesions

theorem pooledAblationCompatibility (s x y z t : ℤ) :
    (∃ a b c : ℤ, a + b + c = s ∧ Downward a b c x y z t) ↔
    (x ≤ t ∧ y ≤ t ∧ z ≤ t) ∧
    (t-z ≤ Upper s t x y z ∧ t-y ≤ Upper s t x z y ∧ t-x ≤ Upper s t y z x) ∧
    (3*t - x - y - z ≤ s ∧ s ≤ Upper s t x y z + Upper s t x z y + Upper s t y z x) := by sorry

end MindUpload.PooledLesions
