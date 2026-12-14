-- Prove2me | Theorems.hex_68.hex_36.Thm_MindUpload_RatioTable_exactSampleGridFromPrimitiveConfusionRatios
-- name    : MindUpload.RatioTable.exactSampleGridFromPrimitiveConfusionRatios
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T02:35:24.645571+00:00
-- url     : https://prove2.me/theorems/6836e779-5f0c-586e-a6c3-42277df17b12
-- title:
--   Exact sample-size grid imposed by jointly reported precision, recall, and specificity
-- statement:
--   OpenRI motivates checking whether exact reported metrics can arise from one common set of counts. Write the four positive cells of a binary classification table in order as true positives, false positives, false negatives and true negatives. Let $a,b,c,d$ be a positive integer reference vector with greatest common divisor 1, certified by integers $i,j,k,l$ with $ia+jb+kc+ld=1$. A benchmark claims that its precision, recall and specificity are exactly $a/(a+b)$, $a/(a+c)$ and $d/(b+d)$, respectively, on $N>0$ evaluated cases.
--
--   Prove that a positive integer confusion table with these three metrics and total $N$ exists if and only if
--   $$
--   a+b+c+d\mid N.
--   $$
--   For example, exact precision $3/5$, recall $2/3$ and specificity $3/4$ are represented by $(6,4,3,12)$, and require $N$ to be a positive multiple of 25. The Lean statement expresses the ratios by cross multiplication and assumes the explicit integer certificate of primitivity. This is a consistency check for exact fractions and positive cell counts, not a test for rounded percentages or a claim about performance on a new sample.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.RatioTable

theorem exactSampleGridFromPrimitiveConfusionRatios
    (a b c d N : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hN : 0 < N)
    (hPrim : ∃ i j k l : ℤ, i*a+j*b+k*c+l*d=1) :
    (∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      A+B+C+D=N ∧ a*B=b*A ∧ a*C=c*A ∧ b*D=d*B) ↔ a+b+c+d ∣ N := by sorry

end MindUpload.RatioTable
