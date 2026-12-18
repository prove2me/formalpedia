-- Prove2me | Theorems.hex_93.hex_c3.Thm_TTIDecodePTAS_lemma_12
-- name    : TTIDecodePTAS.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:42.034665+00:00
-- url     : https://prove2.me/theorems/93c3d657-962f-57cb-a29d-635540dbd60c
-- title:
--   Lemma 12 (Rerouting Property for 2D TTI codes) (corrected: Property 8 clause 3 bounds the weight increase)
-- statement:
--   For every 2D TTI code there are constants $g',\beta'$ such that for every $s_0\ge3$, every $L=s_0 2^{i_0}$, every line offsets $(c,d)$, every portal parameter $m'\ge2$ ($m=(3m'-2)q$) and every syndrome $\sigma$ without any excitation on plaquettes adjacent to the boundary of any shifted square, $\sigma$ has the Rerouting Property 8 with constants $g',\beta'$ (buffers of width two): for every shift $(a,b)$, every error $e_0$ with syndrome $\sigma$ and every level-$i$ segment $T$, the restriction $e$ of $e_0$ to the interior of $T$ is equivalent to some $e'$ supported on $B_T$ with $\operatorname{supp}e'\cap T\subseteq P_T$, $|\operatorname{supp}e'\cap T|\le\beta'|e|$ and
--   $$|e'|\le\Bigl(1+\frac{g'L}{2^im}\Bigr)|e|.$$
--
--   **Formalization Note** The constants are uniform in $L$, $m'$, $\sigma$ and the shift (the paper's proof gives $\beta'=4q$, $g'=24q^2$).
--
--   Differences from the source:
--   - correction: Property 8 clause 3 "|e′| ≤ (g′L/(2^i m))|e|" (p. 12) → |e′| ≤ (1 + g′L/(2^i m))|e|; reason: on segments shorter than m/g′ the printed clause fails for a single-qubit e (DISPROOF.md §2); Theorem 5 uses it only as the weight increase (Eq. (11))
--   - reading: "2D TTI code" → IsTwoDimTTI with the Sec. II string-operator structure; reason: the proof moves excitations through J_k using exactly these facts (pp. 4–5, 16)
--   - reading: s₀ a power of two → any s₀ ≥ 3, and m′ ≥ 2; reason: the proof invokes Lemma 6 (s₀ ≥ 3) and "assumes that m′ ≥ 2" (p. 17)
--   - reading: "adjacent to the boundary of any shifted square" → a corner on a line x ≡ c or y ≡ d (mod s₀); reason: every line bounds level-i₀ squares (p. 5)
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Lemma 12, pp. 16–17 (PDF 16–17), Fig. 4(c), Eq. (19)

import Mathlib
import Definitions.hex_3a.hex_5a.Def_TTIDecodePTAS_Properties

namespace TTIDecodePTAS

/-- **Lemma 12** (Rerouting Property for 2D TTI codes, p. 16). For every 2D TTI code there are
constants `g′, β′` such that for every `s₀ ≥ 3`, `L = s₀ 2^{i₀}`, offsets `(c, d)`, portal parameter
`m' ≥ 2` and every syndrome `σ` without excitations on plaquettes adjacent to a line, `σ` has the
Rerouting Property 8 with constants `g′, β′` (buffer width two). -/
theorem lemma_12 (C : TTICode) (hC : IsTwoDimTTI C) :
    ∃ g' β' : ℝ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
      ∀ c d : ℕ, c < s0 → d < s0 → ∀ m' : ℕ, 2 ≤ m' → ∀ σ : Gen C L → ZMod 2,
        ClearOfLines C s0 c d σ → Rerouting C s0 i0 c d 2 m' σ g' β' := by sorry

end TTIDecodePTAS
