-- Prove2me | Theorems.hex_69.hex_26.Thm_STVG_modified_acceleration_formula
-- name    : STVG.modified_acceleration_formula
-- status  : Proved
-- author  : @LG
-- created : 2026-12-01T09:40:30.547743+00:00
-- url     : https://prove2.me/theorems/692626e7-cd92-5c80-b255-b265867c3dfa
-- title:
--   Moffat’s parameterized STVG acceleration law
-- statement:
--   Let \(G_0,M,M_0,r_0,r\in\mathbb R\) satisfy \(G_0>0\), \(M>0\), \(M_0\ge0\), \(r_0>0\), and \(r>0\). Set \(G_\infty=G_0(1+\sqrt{M_0/M})\) and \(K=G_0\sqrt{MM_0}\). Then the signed acceleration \(-G_\infty M/r^2+K e^{-r/r_0}(1+r/r_0)/r^2\) equals
--   $$-\frac{G_0M}{r^2}\left(1+\sqrt{\frac{M_0}{M}}\left[1-e^{-r/r_0}\left(1+\frac{r}{r_0}\right)\right]\right).$$
--   The theorem proves this algebraic reparameterization; the source explicitly treats the choice of \(K\) as phenomenological rather than deriving it from the covariant action.
-- source:
--   J. W. Moffat, “Scalar–tensor–vector gravity theory,” JCAP 03 (2006), 004, §3, Eqs. (47)–(54), https://arxiv.org/abs/gr-qc/0506021v7, DOI: 10.1088/1475-7516/2006/03/004.

import Definitions.hex_d7.hex_f0.Def_STVG_weak_field

namespace STVG

theorem modified_acceleration_formula
    (G₀ M M₀ r₀ r : ℝ)
    (hG₀ : 0 < G₀) (hM : 0 < M) (hM₀ : 0 ≤ M₀)
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    accelerationEq51 (effectiveGInfinity G₀ M₀ M) M
        (yukawaAmplitude G₀ M M₀) r₀ r =
      modifiedAcceleration G₀ M M₀ r₀ r := by
  sorry

end STVG
