-- Prove2me | Theorems.hex_d1.hex_fd.Thm_FiniteEnergyPlane_exists_extension_local_boundary_puncture
-- name    : FiniteEnergyPlane.exists_extension_local_boundary_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:04:45.465337+00:00
-- url     : https://prove2.me/theorems/d1fd1de0-8433-52d0-a70a-9a6d55ffca31
-- title:
--   Hofer's boundary puncture theorem near a single boundary point
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$. Let $e:\mathbb{C}\to\mathbb{R}^4$ be smooth and embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho(0)$ be a compact set of parameters at which the characteristic field of $e$ does not vanish. Let $D$ be the closed unit disk, $\mathring D$ the open one, $z^*=e^{2\pi i t_0}$ and $r>0$.
--
--   Let $v$ be smooth and nonvanishing on $(D\cap B_r(z^*))\setminus\{z^*\}$, $\tilde J$-holomorphic on $\mathring D\cap B_r(z^*)$ with finite Hofer energy there, and mapping $(\partial D\cap B_r(z^*))\setminus\{z^*\}$ into $e(K)$. Then there are $0<s<r$ and a map $w$, smooth on $D\cap \bar B_s(z^*)$, with $w=v$ on $(D\cap\bar B_s(z^*))\setminus\{z^*\}$.
--
--   Role: the local form of Hofer (1993), Theorem 32 (`FiniteEnergyPlane.exists_extension_boundary_puncture`): a boundary puncture of a finite-energy half-disk with boundary on $e(K)$ is removable, with no hypothesis away from the puncture. It applies to local limits of disks that may bubble elsewhere.
--
--   **Formalization Note** Same conventions as `FiniteEnergyPlane.exists_extension_boundary_puncture` (`IsEmbeddedDisk`, `charField`, `energy`, `Jtilde`), with the puncture at `ccwLoop 1 t₀` $=e^{2\pi i t_0}$ instead of $1$ and every hypothesis restricted to `ball (ccwLoop 1 t₀) r`. Smoothness at boundary points is `ContDiffOn` within the closed disk.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 32, near a single boundary point. Let `e` embed a disk of radius `ρ > 1`
into `S` and let `K ⊆ ball 0 ρ` be a compact set of parameters at which the characteristic field of
`e` does not vanish. Let `z* = e^{2πi t₀}` and `r > 0`, and let `v` be smooth and nonvanishing on the
closed unit disk within distance `r` of `z*`, minus `z*`, `J̃`-holomorphic with finite energy on the
open disk within distance `r` of `z*`, and mapping the unit circle within distance `r` of `z*`, minus
`z*`, into `e(K)`. Then for some `0 < s < r`, `v` agrees off `z*` with a map that is smooth on the
closed unit disk within distance `s` of `z*`. -/
theorem exists_extension_local_boundary_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (t₀ r : ℝ) (hr : 0 < r) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}))
    (hv₀ : ∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v)
    (hE : energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ ∃ w : ℂ → V 1,
      ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ closedBall (ccwLoop 1 t₀) s) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall (ccwLoop 1 t₀) s, z ≠ ccwLoop 1 t₀ → w z = v z := by
  sorry

end FiniteEnergyPlane
