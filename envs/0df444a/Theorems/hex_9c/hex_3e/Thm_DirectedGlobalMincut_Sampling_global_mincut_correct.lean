-- Prove2me | Theorems.hex_9c.hex_3e.Thm_DirectedGlobalMincut_Sampling_global_mincut_correct
-- name    : DirectedGlobalMincut.Sampling.global_mincut_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:47:04.229052+00:00
-- url     : https://prove2.me/theorems/9c3ebe10-12e2-4b72-a597-90e76d4f7ceb
-- title:
--   Correctness of Theorem 1.1: the algorithm returns a global mincut w.p. $\ge 1-2\cdot 2^{-R}$
-- statement:
--   End-to-end correctness of the sampling algorithm for directed global minimum cut (Theorem 1.1, without running time).
--
--   Let $G$ be a directed graph on $n$ vertices with root $r$ and nonnegative integer weights $w$, and let $G^{\mathrm{rev}}$ be its reversal. For $G$ and for $G^{\mathrm{rev}}$ separately, suppose:
--
--   1. $k_1$ (resp. $k_2$) is the rooted min-cut value, attained by a rooted cut $U_1$ (resp. $U_2$);
--   2. $L_1\le k_1<\tfrac43L_1$ (resp. $L_2\le k_2<\tfrac43L_2$);
--   3. $\mathrm{rec}_1$ (resp. $\mathrm{rec}_2$) is a cut-recovery map with the guarantee of Theorem 2.1: it always returns a rooted cut, and a rooted minimum cut whenever the input arborescence 1-respects some rooted minimum cut.
--
--   Let $2^t\ge16n$. Then there are tree distributions $\mu_1$ on spanning $r$-arborescences of $G$ and $\mu_2$ on those of $G^{\mathrm{rev}}$ with the following property. Draw $R$ trees from each, independently. Take cheapest candidates $\mathrm{rec}_1(T_{i_0})$ and $\mathrm{rec}_2(T'_{j_0})$ and return
--   $$S=\begin{cases}\mathrm{rec}_1(T_{i_0}) & \text{if } w(\delta^-_G(\mathrm{rec}_1(T_{i_0})))\le w(\delta^-_{G^{\mathrm{rev}}}(\mathrm{rec}_2(T'_{j_0}))),\\ V\setminus\mathrm{rec}_2(T'_{j_0}) & \text{otherwise.}\end{cases}$$
--   The probability that $S$ is not a global minimum cut of $G$ is at most
--   $$2\cdot2^{-R}.$$
--
--   This assembles the correctness argument of the paper: tree sampling with marginal contraction, cut recovery from a 1-respecting tree, independent repetition, and the reduction of global to rooted minimum cut.
--
--   **Formalization Note** The two $R$-fold product laws are written as sums over pairs of tuples weighted by $\prod_i\mu_1(x_i)\prod_j\mu_2(y_j)$; the bad event is the indicator inside the sum.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 'Rooted minimum cut' (global mincut = smaller of rooted mincuts in G and its reversal) and proof of Theorem 1.1, p. 3 (sample O(log n) trees, recover a cut from each via Theorem 2.1, return the minimum candidate); correctness part of Theorem 1.1; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical
namespace DirectedGlobalMincut.Sampling

theorem global_mincut_correct {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hcut₁ : ∀ S, IsRootedCut r S → k₁ ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hcut₂ : ∀ S, IsRootedCut r S → k₂ ≤ ∑ e ∈ (reverseGraph G).enteringArcs S, w e)
    (U₁ U₂ : Finset (Fin n)) (hU₁ : IsRootedCut r U₁) (hU₂ : IsRootedCut r U₂)
    (hU₁k : ∑ e ∈ G.enteringArcs U₁, w e = k₁) (hU₂k : ∑ e ∈ (reverseGraph G).enteringArcs U₂, w e = k₂)
    (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₁k : L₁ ≤ k₁) (hL₂k : L₂ ≤ k₂)
    (hk₁L : (k₁ : ℝ) < 4 / 3 * L₁) (hk₂L : (k₂ : ℝ) < 4 / 3 * L₂)
    (t : ℕ) (ht : 16 * n ≤ 2 ^ t) (R : ℕ) (rec₁ rec₂ : Finset (Fin m) → Finset (Fin n))
    (hrec₁ : ∀ T, IsTree G r T → IsRootedCut r (rec₁ T))
    (hrec₁' : ∀ T, IsTree G r T →
      (∃ V, IsRootedMinimum G (fun e => (w e : ℝ)) r V ∧ OneRespects G T V) →
      IsRootedMinimum G (fun e => (w e : ℝ)) r (rec₁ T))
    (hrec₂ : ∀ T, IsTree (reverseGraph G) r T → IsRootedCut r (rec₂ T))
    (hrec₂' : ∀ T, IsTree (reverseGraph G) r T →
      (∃ V, IsRootedMinimum (reverseGraph G) (fun e => (w e : ℝ)) r V ∧
        OneRespects (reverseGraph G) T V) →
      IsRootedMinimum (reverseGraph G) (fun e => (w e : ℝ)) r (rec₂ T)) :
    ∃ μ₁ μ₂ : PMF (Finset (Fin m)), (∀ T ∈ μ₁.support, IsTree G r T) ∧
      (∀ T ∈ μ₂.support, IsTree (reverseGraph G) r T) ∧
      ∑ x : Fin R → Finset (Fin m), ∑ y : Fin R → Finset (Fin m),
        (∏ i, (μ₁ (x i)).toReal) * (∏ i, (μ₂ (y i)).toReal) *
        (if ∀ i₀ j₀,
            (∀ i, cutWeight G (fun e => (w e : ℝ)) (rec₁ (x i₀)) ≤
              cutWeight G (fun e => (w e : ℝ)) (rec₁ (x i))) →
            (∀ j, cutWeight (reverseGraph G) (fun e => (w e : ℝ)) (rec₂ (y j₀)) ≤
              cutWeight (reverseGraph G) (fun e => (w e : ℝ)) (rec₂ (y j))) →
            IsMinimumCut G (fun e => (w e : ℝ))
              (if cutWeight G (fun e => (w e : ℝ)) (rec₁ (x i₀)) ≤
                  cutWeight (reverseGraph G) (fun e => (w e : ℝ)) (rec₂ (y j₀))
                then rec₁ (x i₀) else Finset.univ \ rec₂ (y j₀))
          then 0 else 1) ≤ 2 * (1 / 2) ^ R := by sorry

end DirectedGlobalMincut.Sampling
