-- Prove2me | Theorems.hex_5e.hex_19.Thm_MindUpload_PairSumEnergy_exactEnergyFromUnsignedPairSums
-- name    : MindUpload.PairSumEnergy.exactEnergyFromUnsignedPairSums
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T20:36:44.481338+00:00
-- url     : https://prove2.me/theorems/5e197d0c-d4b8-51f1-9287-5c8d1d371bdd
-- title:
--   Exact state energy candidates from three unsigned pair-sum measurements
-- statement:
--   LeanNeuro asks which state properties can be reconstructed from incomplete measurements. Consider a synthetic three-component state $(x,y,z)\in\mathbb R^3$ measured by three labeled pair-sum channels. The device stores only the exact magnitudes $a=|x+y|$, $b=|y+z|$, $c=|z+x|$. We want to audit a separate proposed squared energy $E=x^2+y^2+z^2$ when the three signs have been lost.
--
--   For nonnegative $a,b,c$, put $K=4(a^2+b^2+c^2)-4E$. Prove that a state with these four reports exists if and only if
--   $$
--   K\in\{(a+b+c)^2,(-a+b+c)^2,(a-b+c)^2,(a+b-c)^2\}.
--   $$
--   In particular there can be four distinct exact energy values, not just an interval of possibilities. For example $a=1,b=2,c=4$ gives $E\in\{35/4,59/4,75/4,83/4\}$. This is a noiseless audit for the specified synthetic pair-sum channels; it does not assume a physical measurement system implements these channels or guarantee recovery of the state itself.
-- source:
--   https://mind-upload.com/projects/leanneuro/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.PairSumEnergy

theorem exactEnergyFromUnsignedPairSums (a b c E : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∃ x y z : ℝ, |x+y|=a ∧ |y+z|=b ∧ |z+x|=c ∧ x^2+y^2+z^2=E) ↔
    let K := 4*(a^2+b^2+c^2)-4*E
    K=(a+b+c)^2 ∨ K=(-a+b+c)^2 ∨ K=(a-b+c)^2 ∨ K=(a+b-c)^2 := by sorry

end MindUpload.PairSumEnergy
