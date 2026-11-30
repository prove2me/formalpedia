-- Prove2me | Theorems.hex_75.hex_c5.Thm_ParallelDiffusionLB_NearIsotropic_infra_layout_join
-- name    : ParallelDiffusionLB.NearIsotropic.infra_layout_join
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:35:53.000202+00:00
-- url     : https://prove2.me/theorems/75c50eae-06cb-46aa-b4d2-feea0e2f5337
-- title:
--   Block, padding and concatenation maps of a layout
-- statement:
--   Fix a layout: $B\ge1$ blocks of dimension $m\ge1$ and $d_{\rm pad}\ge0$ padding coordinates, so $d=Bm+d_{\rm pad}$. Let $\mathrm{join}:(\mathbb R^m)^B\times\mathbb R^{d_{\rm pad}}\to\mathbb R^d$ concatenate block vectors and the padding vector, and let $x\mapsto x_j$ and $x\mapsto x_{\rm pad}$ read off block $j$ and the padding of $x\in\mathbb R^d$. Then:
--
--   1. $\mathrm{join}(x,z)_j=x_j$ and $\mathrm{join}(x,z)_{\rm pad}=z$;
--   2. $\mathrm{join}\big((x_j)_j,x_{\rm pad}\big)=x$;
--   3. $\|\mathrm{join}(x,z)\|^2=\sum_j\|x_j\|^2+\|z\|^2$;
--   4. $\mathrm{join}$ is linear (additive and homogeneous);
--   5. $\mathrm{join}$, the block maps and the padding map are continuous.
--
--   These are the bookkeeping facts behind every blockwise computation in the construction.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, §3 Construction and Appendix A (block decomposition), pp. 8, 18

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_layout_join (L : Layout) :
    (∀ (x : Fin L.B → E L.m) (z : E L.pad) (j : Fin L.B), L.block (L.join x z) j = x j) ∧
    (∀ (x : Fin L.B → E L.m) (z : E L.pad), L.padding (L.join x z) = z) ∧
    (∀ x : E L.d, L.join (L.block x) (L.padding x) = x) ∧
    (∀ (x : Fin L.B → E L.m) (z : E L.pad), ‖L.join x z‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 + ‖z‖ ^ 2) ∧
    (∀ (x x' : Fin L.B → E L.m) (z z' : E L.pad), L.join x z + L.join x' z' = L.join (x + x') (z + z')) ∧
    (∀ (c : ℝ) (x : Fin L.B → E L.m) (z : E L.pad), c • L.join x z = L.join (c • x) (c • z)) ∧
    Continuous (fun p : (Fin L.B → E L.m) × E L.pad => L.join p.1 p.2) ∧
    (∀ j, Continuous (fun x : E L.d => L.block x j)) ∧ Continuous (fun x : E L.d => L.padding x) := by sorry
end ParallelDiffusionLB.NearIsotropic
