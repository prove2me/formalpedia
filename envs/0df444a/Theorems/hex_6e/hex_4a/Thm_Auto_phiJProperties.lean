-- Prove2me | Theorems.hex_6e.hex_4a.Thm_Auto_phiJProperties
-- name    : Auto.phiJProperties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:58:09.354959+00:00
-- url     : https://prove2.me/theorems/6e4a3bfc-1d8f-5b25-ad35-b8bc390f2bca
-- title:
--   Auto: phi JProperties
-- statement:
--   **Lemma.**
--
--   Let $\Psi:\mathbb{R}^2\to\mathbb{R}$ be a non-zero Schwartz function such that for all
--   $u=(u_0,u_1)\in\mathbb{R}^2$,
--
--   $$
--   \Psi(u_0,u_1)=\Psi(u_1,u_0).
--   $$
--
--   Assume also that for every bounded measurable $g:\mathbb{R}\to\mathbb{R}$,
--
--   $$
--   \int_{\mathbb{R}^2}g(u_0)g(u_1)\Psi(u)\,du\ge0,
--   $$
--
--   and that
--
--   $$
--   \mathrm{supp}(\widehat{\Psi}) \subset \mathrm{Ann}_1(1, 2^3)^2
--   $$
--
--   and, for $a\in [3)$ and $\xi \in \mathbb{R}$,
--
--   $$
--   \Big|\tfrac{d^a}{d\xi^{a}} \widehat{\Psi}(\xi,-\xi)\Big| \leq 1.
--   $$
--
--   Let $(\phi_0,\phi_1)$ be a universal pair. There exists a real even smooth function
--   $\psi:\mathbb{R}\to \mathbb{R}$ such that
--
--   1. For all $\xi\in\mathbb{R}$,
--
--      $$
--   \widehat{\psi}(\xi)^2 = 2 (\widehat{\phi_{0,-5}}-\widehat{\phi_{1,5}})(\xi)^2 -
--      \widehat{\Psi}(\xi,-\xi).
--      $$
--
--   1. $\widehat{\psi}$ is supported in $\textup{Ann}_1(1,2^6)$.
--
--   1. For all $a\in [3)$ and $\xi\in \mathbb{R}$,
--
--      $$
--      |\widehat{\psi}^{(a)}(\xi)|\le C_{\text{lem:Phij\_prop}},
--      $$
--
--      where
--
--      $$
--      C_{\text{lem:Phij\_prop}}=2^{12}C_{\text{Universal pair}}.
--      $$
--
--   See also `Auto.phiJProperties`, `Auto.uniPair`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2436-L2599
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2436-L2599

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.phiJProperties (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ) (hPsi : Psi ≠ 0)
    (hsym : ∀ u, Psi u = Psi (WithLp.toLp 2 ![u 1, u 0]))
    (hpos : ∀ g : ℝ → ℝ, Auto.aux_bounded g →
      0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2), g (u 0) * g (u 1) * Psi u)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi x : ℂ))) ⊆
        Auto.aux_productSet
          (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (fun z : ℝ ↦ FourierTransform.fourier
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi x : ℂ))
          (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1) :
    ∃ psi : SchwartzMap ℝ ℝ,
      (∀ xi : ℝ,
        FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ)) xi ^ 2 =
          2 * (FourierTransform.fourier (fun x : ℝ ↦ (phi0 x : ℂ)) (2 ^ (-5 : ℤ) * xi) -
            FourierTransform.fourier (fun x : ℝ ↦ (phi1 x : ℂ)) (2 ^ (5 : ℤ) * xi)) ^ 2 -
            FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi x : ℂ))
              (WithLp.toLp 2 ![xi, -xi])) ∧
      (∀ x : ℝ, psi (-x) = psi x) ∧
      Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
        Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6) ∧
      (∀ m : ℕ, m < 3 → ∀ xi : ℝ,
        ‖iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) xi‖ ≤
            C_phiJProperties) := by sorry
