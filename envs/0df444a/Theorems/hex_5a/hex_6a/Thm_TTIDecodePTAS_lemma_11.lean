-- Prove2me | Theorems.hex_5a.hex_6a.Thm_TTIDecodePTAS_lemma_11
-- name    : TTIDecodePTAS.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:41.761997+00:00
-- url     : https://prove2.me/theorems/5a6a22d4-a767-54f7-9876-e88a32ffa9ad
-- title:
--   Lemma 11 (Patching Property for 2D TTI codes) (corrected: Property 7 clause 3 reads $\operatorname{supp}e'\cap T'\subseteq T$)
-- statement:
--   For every 2D TTI code there are constants $g,\beta$ such that for every $s_0\ge3$, every $L=s_0 2^{i_0}$, every line offsets $(c,d)$ and every syndrome $\sigma$ without any excitation on plaquettes adjacent to the boundary of any shifted square, $\sigma$ has the Patching Property 7 with constants $g,\beta$ (buffers of width two): for every shift $(a,b)$, every error $e_0$ with syndrome $\sigma$ and every segment $T$ of length $s$, the restriction $e$ of $e_0$ to the interior of $T$ is equivalent to some $e'$ supported on $B_T$ with $|e'|\le gs$, $|\operatorname{supp}e'\cap T|\le\beta$, and $\operatorname{supp}e'\cap T'\subseteq T$ for every other segment $T'$ of level at most that of $T$.
--
--   **Formalization Note** The constants are uniform in $L$, $\sigma$ and the shift (the paper's proof gives $g=\beta=4q$).
--
--   Differences from the source:
--   - correction: Property 7 clause 3 "supp e′ ∩ T′ = ∅" (p. 12) → supp e′ ∩ T′ ⊆ T; reason: the printed clause contradicts clause 2 when T lies inside a longer collinear segment and fails for the toric code (DISPROOF.md §1); the proof cites Lemma 6, about B_T ∖ T
--   - reading: "2D TTI code" → IsTwoDimTTI with the Sec. II string-operator structure; reason: the proof moves excitations "through J to a single location" using exactly these facts (pp. 4–5, 16)
--   - reading: s₀ a power of two (≥ 192qw/ε in the main proof) → any s₀ ≥ 3; reason: the proof invokes Lemma 6, whose hypothesis is s₀ ≥ 3
--   - reading: "adjacent to the boundary of any shifted square" → a corner on a line x ≡ c or y ≡ d (mod s₀); reason: every line bounds level-i₀ squares (p. 5)
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Lemma 11, pp. 15–16 (PDF 15–16), Fig. 4(a)–(b)

import Mathlib
import Definitions.hex_3a.hex_5a.Def_TTIDecodePTAS_Properties

namespace TTIDecodePTAS

/-- **Lemma 11** (Patching Property for 2D TTI codes, p. 15). For every 2D TTI code there are
constants `g, β` such that for every `s₀ ≥ 3`, `L = s₀ 2^{i₀}`, offsets `(c, d)` and every syndrome
`σ` without excitations on plaquettes adjacent to a line, `σ` has the Patching Property 7 with
constants `g, β` (buffer width two). -/
theorem lemma_11 (C : TTICode) (hC : IsTwoDimTTI C) :
    ∃ g β : ℝ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
      ∀ c d : ℕ, c < s0 → d < s0 → ∀ σ : Gen C L → ZMod 2,
        ClearOfLines C s0 c d σ → Patching C s0 i0 c d 2 σ g β := by sorry

end TTIDecodePTAS
