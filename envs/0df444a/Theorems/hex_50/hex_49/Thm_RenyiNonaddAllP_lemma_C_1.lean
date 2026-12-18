-- Prove2me | Theorems.hex_50.hex_49.Thm_RenyiNonaddAllP_lemma_C_1
-- name    : RenyiNonaddAllP.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:15.440682+00:00
-- url     : https://prove2.me/theorems/50493712-c4e5-5522-ae79-2f8fa787a253
-- title:
--   Lemma C.1 (reduction of the entropy minimum): minimizers $(x,\frac{1-x}{k-1},\dots)$; $\min_{K_{k,t}}S_1=h_k(L^*_{k,t})\ge h_k(L)$
-- statement:
--   Let $k\ge2$ and assume $\frac1{k(k-1)}<t<1-\frac1k$ and $\bar u_{k,t}=(\sqrt{t(1-k^{-1})}+\sqrt{(1-t)k^{-1}})^2<\frac14$. Then every minimizer of $S_1$ on $\Lambda_{k,t}$ is, up to a permutation of the coordinates, of the form $(x,\frac{1-x}{k-1},\dots,\frac{1-x}{k-1})$ with $x>\frac1k$. Consequently, with $L^*_{k,t}=\max_{\lambda\in\Lambda_{k,t}}\lambda_1$ and $h_k(x)=-x\log x-(1-x)\log\frac{1-x}{k-1}$,
--   $$\min_{\sigma\in K_{k,t}}S_1(\sigma)=h_k(L^*_{k,t})\ge h_k(L)\quad\text{for every }L\in[L^*_{k,t},1).\qquad(111)$$
--
--   Differences from the source:
--   - encoding: min_{σ ∈ K_{k,t}} (a minimum) → sInf of the image (minK / sInf); reason: the set is compact and nonempty for 0 < t < 1 and the function is continuous, so the infimum is the attained minimum; values are bounded below by 0
--   - encoding: Λ_{k,t} = {u/Σu : u ∈ D_{k,t}} → Lam k t requires Σ_i u_i > 0; reason: the quotient is undefined at Σu = 0; for t > 1/k² no u ∈ D_{k,t} has Σu = 0, so nothing is removed in the paper's range; asymptotic statements only see large k
--   - encoding: "up to a permutation of the coordinates, of the form (x, (1−x)/(k−1), …)" → ∃ σ : Perm (Fin k), ∃ x > 1/k, ∀ i, λ(σ i) = (x if i = 0 else (1−x)/(k−1)); reason: coordinates are 0-indexed
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Lemma C.1, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Lemma C.1** (Reduction of the entropy minimum; arXiv:2607.15210v2, p. 21). Assume
`1/(k(k−1)) < t < 1 − 1/k` and `ū_{k,t} < 1/4`. Every minimizer of `S_1` on `Λ_{k,t}` is, up to a
permutation of the coordinates, `(x, (1−x)/(k−1), …, (1−x)/(k−1))` with `x > 1/k`; and
`min_{σ ∈ K_{k,t}} S_1(σ) = h_k(L*_{k,t}) ≥ h_k(L)` for every `L ∈ [L*_{k,t}, 1)` (111). -/
theorem lemma_C_1 (k : ℕ) (hk2 : 2 ≤ k) (t : ℝ)
    (ht1 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) < t) (ht2 : t < 1 - 1 / (k : ℝ))
    (hu : ubar k t < 1 / 4) :
    (∀ l ∈ Lam k t, (∀ m ∈ Lam k t, renyiVec 1 l ≤ renyiVec 1 m) →
      ∃ (σ : Equiv.Perm (Fin k)) (x : ℝ), 1 / (k : ℝ) < x ∧
        ∀ i : Fin k, l (σ i) = if i.val = 0 then x else (1 - x) / ((k : ℝ) - 1)) ∧
    minK 1 k t = hk k (Lstar k t) ∧
    ∀ L : ℝ, Lstar k t ≤ L → L < 1 → hk k L ≤ hk k (Lstar k t) := by sorry

end RenyiNonaddAllP
