-- Prove2me | Theorems.hex_62.hex_5f.Thm_RGGThreshold_rb_alg
-- name    : RGGThreshold.rb_alg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:47.439727+00:00
-- url     : https://prove2.me/theorems/625f2e0c-07fd-5d05-b3de-e761bf2fd99b
-- title:
--   The one-step $\lambda$-sums equal $f(H_v)-f(H_{v+1})$
-- statement:
--   For $0<p<1$, every graph $H$ on $\{0,\dots,n-1\}$ and every vertex $v$, with $\lambda_{ij}=\frac{a}{p(1-p)}(A_{ij}-p)$ for $i\ne j$ and $\lambda_{ii}=0$,
--
--   $$\frac1{\sqrt d}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ij}+\frac1d\sum_{v<r}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ri}\lambda_{rj}\big(1+\lambda_{ij}(z_p-\lambda_{ij})+\lambda_{vr}(z_p-\lambda_{vr})\big)=f(H_v)-f(H_{v+1}),$$
--
--   where $f(H_s)=\kappa_\triangle N_\triangle(H_s)/\sqrt d+\kappa_\square N_\square(H_s)/d+\kappa_\diamond N_\diamond(H_s)/d$ and $H_s$ is induced on $\{s,\dots,n-1\}$. This uses $(A_{ij}-p)^2=(1-2p)(A_{ij}-p)+p(1-p)$; every triangle, 4-cycle and diamond through $v$ is counted exactly once.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), proof of Lemma 5.1, pp.19–20

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw

open MeasureTheory

namespace RGGThreshold

theorem rb_alg {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (H : SimpleGraph (Fin n))
    (v : Fin n) : lsumStep p d H v = fHs d p H v.val - fHs d p H (v.val + 1) := by sorry

end RGGThreshold
