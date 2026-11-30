-- Prove2me | Theorems.hex_c7.hex_5e.Thm_ParallelDiffusionLB_NearIsotropic_infra_uniform_laws
-- name    : ParallelDiffusionLB.NearIsotropic.infra_uniform_laws
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:35:57.698436+00:00
-- url     : https://prove2.me/theorems/c75e3b32-ac8c-55ba-97df-91baddf7620a
-- title:
--   Codebook, cube, center and instance laws are uniform laws on explicit finite sets
-- statement:
--   Let $V_m=\{-1,+1\}^m$ be the signed cube, indexed by Boolean labels $y\in\{0,1\}^m$ through the injective map $y\mapsto v_y$ with $(v_y)_i=\pm1$. For a finite set of labels $T$, the codebook prior (uniform law on $T$, pushed to the cube) equals the uniform law on the finite set $\{v_y:y\in T\}$, and likewise the full-cube prior is the uniform law on $V_m$.
--
--   For a layout with $B$ blocks of dimension $m$ and $d_{\rm pad}$ padding coordinates, and books $S=(S_1,\dots,S_B)$, the product center law $\mu_S=\big(\bigotimes_j \mathrm{Unif}(S_j)\big)\otimes\mathrm{Unif}(\{\pm1\}^{d_{\rm pad}})$ (concatenated into $\mathbb R^d$) is the uniform law on the finite set of concatenated centers
--   $$\{\,\mathrm{join}\big((v_{y_j})_{j},v_z\big): y_j\in S_j,\ z\in\{0,1\}^{d_{\rm pad}}\,\},$$
--   and the independent codebook law $\bigotimes_j\mathrm{Unif}\binom{V_m}{n_j}$ is the uniform law on the finite set of books whose $j$-th codebook has exactly $n_j$ elements.
--
--   These identities turn every target $\pi_S$ into an equal-weight Gaussian mixture with an explicit finite center set, and every average over the instance law into a finite average.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, Appendix A, eq. (10), p. 18

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_uniform_laws (L : Layout) (S : L.Books) (n : Fin L.B → ℕ) (m : ℕ) (T : Finset (Cube m)) :
    codePrior T = uniformFinset (T.image vertex) ∧
    cubePrior m = uniformFinset ((Finset.univ : Finset (Cube m)).image vertex) ∧
    L.centerLaw S = uniformFinset ((Fintype.piFinset S ×ˢ (Finset.univ : Finset (Cube L.pad))).image
      (fun yz => L.join (fun j => vertex (yz.1 j)) (vertex yz.2))) ∧
    L.instanceLaw n = uniformFinset (Fintype.piFinset fun j =>
      (Finset.univ : Finset (Cube L.m)).powersetCard (n j)) := by sorry
end ParallelDiffusionLB.NearIsotropic
