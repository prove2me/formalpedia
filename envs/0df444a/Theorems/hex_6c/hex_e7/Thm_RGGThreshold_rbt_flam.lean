-- Prove2me | Theorems.hex_6c.hex_e7.Thm_RGGThreshold_rbt_flam
-- name    : RGGThreshold.rbt_flam
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:21.235521+00:00
-- url     : https://prove2.me/theorems/6ce7a615-793f-5319-8c9e-dab905c47f3d
-- title:
--   Second-order regularity of the Mills-type ratio $\lambda=\phi/\Phi$
-- statement:
--   Let $\lambda(t)=\phi(t)/\Phi(t)$, where $\phi,\Phi$ are the standard Gaussian density and distribution function, and put $g(t)=\lambda(t)(\lambda(t)+t)=-\lambda'(t)$. For all real $s,t$:
--
--   1. $g(t)\ge 0$;
--   2. $g$ is locally Lipschitz:
--   $$|g(t)-g(s)|\le 10\,(1+|s|+|t|)^3\,|t-s|;$$
--   3. $\lambda$ has the second-order Taylor expansion
--   $$\big|\lambda(t)-\lambda(s)+g(s)(t-s)\big|\le 10\,(1+|s|+|t|)^3\,(t-s)^2 .$$
--
--   These are the quantitative forms of Lemma 4.2 ($\lambda'=-\lambda(\lambda+t)$, bounded $\lambda''$) that are needed to expand $\lambda_{vij}=\pm\lambda(\alpha_{vij})$ around $\lambda_{ij}$ in Claim 6.2 and to compare the weights $\kappa_{ij}$ with $\frac d2\lambda_{ij}(\lambda_{ij}-z_p)$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Lemma 4.2, p.12 (PDF p.14), used in Claim 6.2, p.23

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbt_flam (s t : ℝ) :
    0 ≤ millsLam t * (millsLam t + t) ∧
    |millsLam t * (millsLam t + t) - millsLam s * (millsLam s + s)| ≤
      10 * (1 + |s| + |t|) ^ 3 * |t - s| ∧
    |millsLam t - millsLam s + millsLam s * (millsLam s + s) * (t - s)| ≤
      10 * (1 + |s| + |t|) ^ 3 * (t - s) ^ 2 := by sorry

end RGGThreshold
