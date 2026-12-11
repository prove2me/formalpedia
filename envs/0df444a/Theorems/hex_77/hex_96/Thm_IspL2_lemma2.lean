-- Prove2me | Theorems.hex_77.hex_96.Thm_IspL2_lemma2
-- name    : IspL2.lemma2
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:36:27.678266+00:00
-- url     : https://prove2.me/theorems/7796a732-1239-580f-97b1-67f24e4eaeb0
-- title:
--   Lemma 3.2 (block-refinement step) for the $\\ell^2$ invariant-subspace construction
-- statement:
--   **Lemma 3.2 (step)** of the $\ell^2$ invariant-subspace construction.
--
--   Let $(K, t)$ be a *block* of size $q \ge 1$ (see the definition bundle: $K$ finite-dimensional with
--   $t$ nilpotent and cyclic), and let $\tau > 0$ with $\|t\| + \tau \le 1$. Then there exist a number of
--   slots $d \ge 2$ (so $D = d + 1 \ge 3$), an operator $S : K^D \to K^D$ and a constant $\mu > 0$ such that
--
--   1. $S$ is again a block, of size $q(d+1)$;
--   2. **(a)** $S$ is $\tau$-close to the diagonal lift $t \otimes 1$: $\|S - (t \otimes 1)\| \le \tau$, and $\|S\| \le 1$;
--   3. **(b) Reach:** for all $v, w \in K^D$ with $\|v\| \le 2$, $\|w\| \le 2$, $\|V^- v\| \ge \frac12$ and
--      $\|V^+ w\| \ge \frac12$ there is $A \in I_1(S)$ with
--      $$\operatorname{Re}\langle w, A v\rangle \ge \mu;$$
--   4. **(c) Split:** for all $A_+, A_- \in I_1(t)$ there is $G \in I_1(S)$ with
--      $$\|G - (A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+)\| \le 24\, L(t)\, \tau,$$
--      where $L(t) \ge 1$ is the constant of the definition bundle.
--
--   Here $V^- v = \sqrt2\, v_0$ and $V^+ v = \sqrt2\, v_{D-1}$ are the boundary-slot maps and
--   $A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+$ is $\mathrm{sepOp}\ d\ A_+\ A_-$ of the bundle.
--   This is the induction step of the construction: it enlarges a block to a strictly larger one while
--   keeping the operator a contraction, arbitrarily close to the old one on the embedded copy, and
--   preserving the two bilinear properties (Reach inside, Split across) that the limit argument needs.
--
--   **Formalization Note** statement transcribed verbatim from `Minimal/Lemma2.lean` of the source
--   repository (namespace renamed); the statement uses only the definition bundle
--   `Definitions.Def_IspL2_Blocks`. The source proof runs Lemma 3.1 on the slots, builds the candidate
--   operator $S$ by an algebraic-geometry-free explicit formula, and verifies (a)--(c) by the norm
--   estimates (1) of the bundle.
-- source:
--   Claude (Anthropic), A counterexample to the invariant subspace problem on l2, 2026, https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces, Minimal/Lemma2.lean, theorem lemma2

import Mathlib
import Definitions.hex_0c.hex_f9.Def_IspL2_Blocks
open scoped InnerProductSpace

namespace IspL2
theorem lemma2 {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (τ : ℝ) (hτ : 0 < τ)
    (hn : ‖t‖ + τ ≤ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ : ℝ), 0 < μ ∧
      IsBlock S (q * (d + 1)) ∧
      -- (a)
      ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
      -- (b) Reach
      (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d K v‖ → 1 / 2 ≤ ‖Vplus d K w‖ →
        ∃ A ∈ I1 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      -- (c) Split
      (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1 t → Am ∈ I1 t →
        ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst t * τ) := by sorry
end IspL2
