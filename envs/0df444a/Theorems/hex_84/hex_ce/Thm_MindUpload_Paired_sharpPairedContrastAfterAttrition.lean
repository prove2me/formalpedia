-- Prove2me | Theorems.hex_84.hex_ce.Thm_MindUpload_Paired_sharpPairedContrastAfterAttrition
-- name    : MindUpload.Paired.sharpPairedContrastAfterAttrition
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T12:34:31.862862+00:00
-- url     : https://prove2.me/theorems/84ce2510-2e22-510d-ac60-a23fc7488e46
-- title:
--   How far can a paired benchmark advantage fall after arbitrary exclusions?
-- statement:
--   In an individual-correspondence benchmark, two models are evaluated on the same $n$ cases using a binary pass criterion. Model A passed $p$ cases and model B passed $q$ cases in the original cohort, but the joint pass table was not retained. Assume $0\le p,q,k\le n$. Exactly $k$ cases are excluded from both models' evaluations, with no restriction on which cases are removed.
--
--   Let the retained contrast be the remaining pass count for A minus that for B. Prove that its minimum over all joint pass tables compatible with the two marginal counts and all common exclusions is
--
--   $$\max\bigl\{p-q-k,\;p-q-\min(p,n-q),\;k-n\bigr\}.$$
--
--   Show both the universal lower bound and attainability. In the formal statement, $\mathrm{both}$ counts joint passes, and $a,b,c$ count excluded A-only passes, B-only passes and tied outcomes, respectively. Ties include both joint passes and joint failures.
--
--   This is a finite sensitivity question motivated by experiment 6 (R11–R12) in the public research guide's “Six experiments built from the literature” section, which calls for fixing the exclusions when recomputing individual correspondence. The bound audits what can happen when those exclusions are not fixed and only original marginal counts are available; it makes no sampling, causal or equivalence claim.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Int.Basic

namespace MindUpload.Paired
def FeasibleAttrition (n p q k both a b c : ℤ) : Prop :=
  0 ≤ both ∧ both ≤ p ∧ both ≤ q ∧ p + q - both ≤ n ∧
  0 ≤ a ∧ a ≤ p - both ∧ 0 ≤ b ∧ b ≤ q - both ∧
  0 ≤ c ∧ c ≤ n - p - q + 2 * both ∧ a + b + c = k

theorem sharpPairedContrastAfterAttrition
    (n p q k : ℤ) (hp : 0 ≤ p) (hpn : p ≤ n) (hq : 0 ≤ q) (hqn : q ≤ n)
    (hk : 0 ≤ k) (hkn : k ≤ n) :
    let L := max (p - q - k) (max (p - q - min p (n - q)) (k - n))
    (∀ both a b c : ℤ, FeasibleAttrition n p q k both a b c →
      L ≤ p - q - a + b) ∧
    (∃ both a b c : ℤ, FeasibleAttrition n p q k both a b c ∧
      p - q - a + b = L) := by sorry

end MindUpload.Paired
