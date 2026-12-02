-- Prove2me | Theorems.hex_a9.hex_65.Thm_UnitaryProducts_Paper_walk_band_jrs_count
-- name    : UnitaryProducts.Paper.walk_band_jrs_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:41:12.847311+00:00
-- url     : https://prove2.me/theorems/a9656a32-ef21-574e-b579-5073cd56fb15
-- title:
--   Paper: walk band jrs count
-- statement:
--   Supports the walk paragraph of §4.3: a band of $m$ eigenvalues of a walk on
--   the arcs
--   $\{e^{-i\theta} : \alpha(s) < \theta < \beta(s)\}$, with gap $g \ge \vartheta > 0$,
--   puts the spectrum in a closed arc of length $2\pi-\vartheta$; the open complement has no eigenvalue.
--   The walk's
--   band is the band of its logarithm in $(\alpha,\beta)$, with spectral gap at least $g$.
--
--   Reading the statement against the paper:
--   * The walk need only be unitary and continuous here (`hW`, `hWc`); the paper's walk is $C^2$.
--   * `trackedCircularBand W α β g` is the band on moving arcs with a continuous positive lower bound
--     `g` for its gap; any such bound is allowed, not only $\Gamma$ itself.
--   * `∃ a, spectrumAvoidsOpenArc W ϑ a` gives the closed-arc hypothesis of the walk comparison
--     by `spectrumAvoidsOpenArc_iff_closedArc`.
--   * Every Hermitian $\Lambda$ with $e^{-i\Lambda} = W$, spectrum in $[a(s), a(s) + 2\pi - \vartheta]$
--     and $C^2$ is covered, in particular the $\Lambda$ of Lemma A.2.
--   * `arcEigenvalueCount (W s) (α s) (β s) = m` counts the eigenvalues on the arc with multiplicity
--     (Definition 2.5); `0 < m` already follows from the band hypotheses and is harmless.
--   * The conclusion `(jrsCoefficientTracked Λ hΛ m g (fun s ↦ Icc (α s) (β s))).1` says that $\Lambda$
--     has a band of $m$ eigenvalues in $[\alpha(s), \beta(s)]$, with endpoints off its spectrum (so the
--     closed and the open interval select the same band) and gap at least $g$: the hypotheses of the
--     Jansen–Ruskai–Seiler coefficient for $\Lambda$.
--
--   The proof follows the paper's: (1) cut at $\alpha(s)$, take the continuous logarithm $G$ with
--   spectrum in $(\alpha, \alpha + 2\pi)$ and its least eigenvalue $a(s)$, which is continuous; the gap
--   puts the spectrum in $[a, a + 2\pi - \vartheta]$ (`walk_band_log`); (2) every $\Lambda$ in that
--   window equals $G$ (`eq_of_evol_eq`), so the band transfers; (3) the count of eigenvalues of
--   $e^{-i\Lambda}$ on the arc is the number of eigenvalues of $\Lambda$ in $[\alpha, \beta]$
--   (`arcEigenvalueCount_evol`). Lean uses the least eigenvalue and the gap directly instead of the
--   paper's arc through the cut; the inequality is the same.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/TrackedBandMultiplicity.lean#L106-L128
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/TrackedBandMultiplicity.lean#L106-L128

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_9b.hex_c5.Def_UnitaryProducts_Walks_TrackedBandMultiplicity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.walk_band_jrs_count [NeZero d] (W : ℝ → 𝕄) (α β g : ℝ → ℝ) (ϑ : ℝ) (m : ℕ)
    (hW : (walk W 1).1) (hWc : ContinuousOn W (Icc (0 : ℝ) 1))
    (hband : trackedCircularBand W α β g) (hϑ : 0 < ϑ)
    (hϑg : ∀ s ∈ Icc (0 : ℝ) 1, ϑ ≤ g s) :
    ∃ a : ℝ → ℝ, spectrumAvoidsOpenArc W ϑ a ∧
      ∀ (Λ : ℝ → 𝕄) (hΛ : ∀ s ∈ Icc (0 : ℝ) 1, (Λ s).IsHermitian),
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1), UnitaryProducts.evol (Λ s) 1 = W s ∧
          ∀ i, (hΛ s hs).eigenvalues i ∈ Icc (a s) (a s+(2*π-ϑ))) →
        ContDiffOn ℝ 2 Λ (Icc (0 : ℝ) 1) → 0 < m →
        (∀ s ∈ Icc (0 : ℝ) 1, arcEigenvalueCount (W s) (α s) (β s) = m) →
        (jrsCoefficientTracked Λ hΛ m g (fun s ↦ Icc (α s) (β s))).1 := by sorry
