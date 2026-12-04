-- Prove2me | Theorems.hex_5e.hex_2e.Thm_FiniteEnergyPlane_exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le
-- name    : FiniteEnergyPlane.exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:55:12.60238+00:00
-- url     : https://prove2.me/theorems/5e2eedf9-00db-5ee5-95b8-2236574b64d0
-- title:
--   Uniform L^q bound on an upper half-disk from uniform boundary half-ball and interior bounds
-- statement:
--   Let $F$ be a normed group, $1\le q\le\infty$, $r\in\mathbb R$, $\varrho>0$, $N\in\mathbb N$, $C_l\in[0,\infty)$, $C_i\ge0$, and let $g_\nu:\mathbb C\to F$ ($\nu\in\mathbb N$) be a.e. strongly measurable. Assume that for every $\nu\ge N$:
--
--   - $\|g_\nu\|_{L^q(B(x_0,\varrho/2)\cap\{\operatorname{Im}z>0\})}\le C_l$ for every real $x_0$ with $|x_0|\le r$;
--   - $\|g_\nu\|_{L^q(\{|z|\le r,\ \operatorname{Im}z\ge\varrho/4\})}\le C_i$.
--
--   Then there is $C\ge0$ with $\|g_\nu\|_{L^q(\{|z|<r,\ \operatorname{Im}z>0\})}\le C$ for every $\nu\ge N$.
--
--   Role: the bookkeeping step that combines boundary half-ball estimates and an interior estimate into a uniform estimate on an upper half-disk, for sequences of maps (for example second derivatives of $J$-holomorphic half-disks).
--
--   **Formalization Note** $C_l$ is an element of `ℝ≥0∞` assumed `≠ ⊤`, $C_i$ and $C$ are in `ℝ≥0`; the norms are `eLpNorm (g ν) q (volume.restrict _)`.
-- source:
--   Standard

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Uniform `L^q` bound on an open upper half-disk from uniform bounds near the boundary and in the
interior. Let `g ν : ℂ → F` be a.e. strongly measurable, `1 ≤ q`, `r` real, `rr > 0`. If for
`ν ≥ N` the `L^q` norm of `g ν` on every upper half-ball `B(x₀, rr/2) ∩ {Im z > 0}` with `x₀` real,
`|x₀| ≤ r`, is at most a finite `Cl`, and on `{‖z‖ ≤ r, Im z ≥ rr/4}` at most `Ci`, then one `C`
bounds the `L^q` norm of `g ν` on `{‖z‖ < r, Im z > 0}` for all `ν ≥ N`. -/
theorem exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le {F : Type*} [NormedAddCommGroup F] (g : ℕ → ℂ → F)
    (hg : ∀ ν, AEStronglyMeasurable (g ν) volume) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (r rr : ℝ) (hrr : 0 < rr) (N : ℕ) (Cl : ℝ≥0∞) (Ci : ℝ≥0)
    (hloc : ∀ ν, N ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (g ν) q (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ Cl)
    (hint : ∀ ν, N ≤ ν →
      eLpNorm (g ν) q (volume.restrict {z : ℂ | ‖z‖ ≤ r ∧ rr / 4 ≤ z.im}) ≤ Ci)
    (hCl : Cl ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ ν, N ≤ ν →
      eLpNorm (g ν) q (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C := by
  sorry

end FiniteEnergyPlane
