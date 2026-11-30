-- Prove2me | Theorems.hex_c9.hex_35.Thm_Auto_cauchySchwarzAtNMinusOne
-- name    : Auto.cauchySchwarzAtNMinusOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:13:32.971716+00:00
-- url     : https://prove2.me/theorems/c935c385-52fc-59fb-ad53-28d3b1345455
-- title:
--   Auto: cauchy Schwarz At NMinus One
-- statement:
--   **Proposition (Cauchy-Schwarz at $n-1$).**
--
--   Let $J\in\mathbb{N}$ with $J\ge1$ and, for $j\in [J)$, let
--   $\rho_j\in W_0((\mathbb{R}^2)^{n-1})$  and $\varphi_j\in W_0(\mathbb{R})$ be real valued.
--   Let $i \in [n-1)$.
--   Define
--
--   $$
--       M=\sum_{j\in [J)} \rho_j *_{e_i^0+e_i^1} (\varphi_j * \varphi_j),
--   $$
--
--   and for $y\in (\mathbb{R}^2)^n$,
--
--   $$
--       \tilde{M}(y)=\sum_{j\in [J)} |\rho_j(y_{[n-1)})| \varphi_j^{\otimes 2}(y_{n-1}).
--   $$
--
--   Then $M\in W_0((\mathbb{R}^2)^{n-1})$ and $\tilde{M}\in W_0((\mathbb{R}^2)^n)$ and for all
--   $\mathbf{F}\in\mathfrak{F}$
--
--   $$
--   |\Lambda_{n-1}(M)(\mathbf{F})| \le
--   \sup_{\mathbf{\tilde{F}}\in\mathfrak{F}}|\Lambda_{n}(\tilde{M})(\mathbf{\tilde{F}})|.
--   $$
--
--   See also `Auto.doublyCauchySchwarzKernel_memW0`,
--   `Auto.cauchySchwarzLift_memW0`,
--   `Auto.cauchySchwarzAtNMinusOne_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3464-L3480
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3464-L3480

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.cauchySchwarzAtNMinusOne
    (k J : ℕ) (hk : 1 ≤ k) (hJ : 1 ≤ J)
    (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (i : Fin k) (F : Fin (k + 1) → SchwartzMap (RealVector (k + 1)) ℝ)
    (hF : F ∈ normalizedFunctionTuples (k + 1)) :
    MemW0 (doublyCauchySchwarzKernel rho phi i) ∧
      MemW0 (cauchySchwarzLift rho phi) ∧
      |prismForm (k + 1) k hk (by omega)
        (doublyCauchySchwarzKernel rho phi i) (fun a x => F a x)| ≤
        sSup (Set.range (fun G : NormalizedFunctionTuple (k + 1) =>
          |prismForm (k + 1) (k + 1) (by omega) le_rfl
            (cauchySchwarzLift rho phi) (fun a x => G.1 a x)|)) := by sorry
