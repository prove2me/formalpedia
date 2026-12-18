-- Prove2me | Theorems.hex_ce.hex_46.Thm_FTQLPhases_lemma_8
-- name    : FTQLPhases.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:28.567636+00:00
-- url     : https://prove2.me/theorems/ce46d3c7-7e7c-5616-b74a-d2bb1e565fbb
-- title:
--   Lemma 8 — pushforward of a $\tau$-bounded distribution under a $k$-dense support map is $\eta$-bounded (corrected: $A'\subseteq V_1$ in (C10))
-- statement:
--   Let $G=(V,E)$ be a graph with maximum degree $z$, $k>0$, $a\in T$ vectors $V\to\mathbb Z_d$ with $\operatorname{supp}a=\{v:a_v\ne0\}$, $V_1,V_2\subseteq V$, $T_1$ the vectors supported in $V_1$, and $f:T_1\to T$ such that every maximal connected component $(\operatorname{supp}f(a))_c$ satisfies $|\operatorname{supp}a\cap(\operatorname{supp}f(a))_c|\ge k|(\operatorname{supp}f(a))_c|$ (C9). Let $\tau_0=(2ez)^{-1/k}$ and $\tau\in(0,\tau_0)$. If $\mathrm{pr}_1$ is $\tau$-bounded, $\sum_{A'\subseteq V_1,A'\supseteq A}\sum_{\operatorname{supp}a=A'}\mathrm{pr}_1(a)=\sum_{\operatorname{supp}a\supseteq A}\mathrm{pr}_1(a)\le\tau^{|A|}$ (C10), then $\mathrm{pr}_2(B)=\sum_{a\in T_1,\ \operatorname{supp}f(a)\cap V_2=B}\mathrm{pr}_1(a)$ (C11) is $\eta$-bounded with $\eta=(\tau/\tau_0)^k/(1-(\tau/\tau_0)^k)$: for every $B\subseteq V_2$,
--   $$\sum_{B'\subseteq V_2,B'\supseteq B}\mathrm{pr}_2(B')=\sum_{a:\operatorname{supp}f(a)\supseteq B}\mathrm{pr}_1(a)\le\eta^{|B|}.\qquad(C12)$$
--
--   Differences from the source:
--   - correction: (C10): Σ_{A′ ∈ V₁: A′ ⊇ A} → Σ_{A′ ⊆ V₁: A′ ⊇ A}; reason: typo: A′ ranges over subsets of V₁ (the sum equals Σ_{a: supp a ⊇ A} over a ∈ T₁, as the same display states); no case excluded
--   - generalization: G has maximum vertex degree z → every vertex has at most z neighbours, z ≥ 1; reason: the bound is monotone in z, so it follows from the exact-degree case; z ≥ 1 loses nothing (a graph of degree ≤ z also has degree ≤ max(z,1)) and avoids τ₀ = (2e·0)^(−1/k), undefined in the printed formula
--   - encoding: pr₁ a probability distribution on T₁, f : T₁ → T → pr₁, f defined on all vectors, used only on T₁ (nonnegative on T₁ with total mass 1 there); reason: values off T₁ never enter the statement
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Lemma 8, p. 30 (Appendix C, Eqs. (C9)-(C12))

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Lemma 8, p. 30 (Appendix C, Eqs. (C9)-(C12)).
`G` is a finite simple graph whose vertices have at most `z ≥ 1` neighbours (an upper bound on the
maximum degree, which only weakens the conclusion; `z ≥ 1` excludes the edgeless boundary case,
where the printed `τ₀ = (2ez)^{−1/k}` is infinite). Vectors are `a : W → ZMod d`, `T₁` the vectors
supported in `V₁`; `pr₁` is a probability distribution on `T₁`; `f` is arbitrary outside `T₁`.
(C10) reads `A' ⊆ V₁` for the printed `A' ∈ V₁`; the sum over `A'` equals the sum over `a`, and
both forms are stated. The conclusion is the whole chain (C12), for every `B ⊆ V₂`.
-/

open Matrix

namespace FTQLPhases

/-- **Lemma 8.** If `pr₁` is `τ`-bounded over the supports of `a ∈ T₁`, `0 < τ < τ₀ = (2ez)^{−1/k}`, and
every maximal connected component of `supp f(a)` meets `supp a` in at least a fraction `k` of its
vertices, then `pr₂(B) = Σ_{a ∈ T₁, supp f(a) ∩ V₂ = B} pr₁(a)` is `η`-bounded,
`η = (τ/τ₀)^k / (1 − (τ/τ₀)^k)`. -/
theorem lemma_8 {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (z : ℕ) (hz : 1 ≤ z)
    (hdeg : ∀ v, nbrCount G v ≤ z) {d : ℕ} [NeZero d] (k : ℝ) (hk : 0 < k) (V₁ V₂ : Finset W)
    (f : (W → ZMod d) → (W → ZMod d))
    (hf : ∀ a : W → ZMod d, Finset.univ.filter (fun v => a v ≠ 0) ⊆ V₁ →
      ∀ C : Finset W, IsMaxConnComp G (Finset.univ.filter (fun v => f a v ≠ 0)) C →
        k * (C.card : ℝ) ≤ ((Finset.univ.filter (fun v => a v ≠ 0)) ∩ C).card)
    (τ : ℝ) (hτ : 0 < τ) (hτ₀ : τ < (2 * Real.exp 1 * z) ^ (-1 / k))
    (pr₁ : (W → ZMod d) → ℝ)
    (hpr : ∀ a, Finset.univ.filter (fun v => a v ≠ 0) ⊆ V₁ → 0 ≤ pr₁ a)
    (hsum : (∑ a ∈ Finset.univ.filter (fun a : W → ZMod d =>
      Finset.univ.filter (fun v => a v ≠ 0) ⊆ V₁), pr₁ a) = 1)
    (hbdd : ∀ A : Finset W,
      (∑ A' ∈ V₁.powerset.filter (fun A' => A ⊆ A'),
        ∑ a ∈ Finset.univ.filter (fun a : W → ZMod d =>
          Finset.univ.filter (fun v => a v ≠ 0) = A'), pr₁ a) ≤ τ ^ A.card) :
    let T₁ := Finset.univ.filter (fun a : W → ZMod d => Finset.univ.filter (fun v => a v ≠ 0) ⊆ V₁)
    let τ₀ := (2 * Real.exp 1 * z) ^ (-1 / k)
    let η := (τ / τ₀) ^ k / (1 - (τ / τ₀) ^ k)
    let pr₂ : Finset W → ℝ := fun B =>
      ∑ a ∈ T₁, if Finset.univ.filter (fun v => f a v ≠ 0) ∩ V₂ = B then pr₁ a else 0
    (∀ A : Finset W, (∑ a ∈ T₁, if A ⊆ Finset.univ.filter (fun v => a v ≠ 0) then pr₁ a else 0) =
        ∑ A' ∈ V₁.powerset.filter (fun A' => A ⊆ A'),
          ∑ a ∈ Finset.univ.filter (fun a : W → ZMod d =>
            Finset.univ.filter (fun v => a v ≠ 0) = A'), pr₁ a) ∧
    ∀ B ⊆ V₂,
      (∑ B' ∈ V₂.powerset.filter (fun B' => B ⊆ B'), pr₂ B') =
        (∑ a ∈ T₁, if B ⊆ Finset.univ.filter (fun v => f a v ≠ 0) then pr₁ a else 0) ∧
      (∑ a ∈ T₁, if B ⊆ Finset.univ.filter (fun v => f a v ≠ 0) then pr₁ a else 0) ≤
        η ^ B.card := by sorry

end FTQLPhases
