-- Prove2me | Theorems.hex_88.hex_9f.Thm_ConstructiveBundling_corollary_4
-- name    : ConstructiveBundling.corollary_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:12.872964+00:00
-- url     : https://prove2.me/theorems/889f0ab1-26af-5f08-b305-31ed411edab6
-- title:
--   Corollary 4 — minimal optimal menu: coverage plus strict best responses
-- statement:
--   Under Assumptions 1 and 2, $M = \{b_1,\dots,b_m\}$ is the minimal optimal menu if and only if $\{t \mid \exists b_i \in M,\ b_i \in \arg\max_{b \in B} \varphi(b,t)\} = T$ and every $b_i$ is a strict best response: $\varphi(b_i, \tilde t) > \max_{b \ne b_i} \varphi(b, \tilde t)$ for some $\tilde t \in T$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: "is a (the) minimal optimal menu" → IsMinimalOptimalMenuMP M (of problem (MP)); reason: the corollaries of Online Appendix K.3 are about the monopolist's problem (proofs via Theorems 1, 2)
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Corollary 4, OA p. 21, PDF p. 67

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope

namespace ConstructiveBundling

/-- **Corollary 4** (arXiv:2502.07863v4, Corollary 4, OA p. 21). Under Assumptions 1 and 2, `{b₁, …, b_m}`
is the minimal optimal menu if and only if
• `{t | ∃ bᵢ ∈ {b₁, …, b_m}, bᵢ ∈ argmax_{b∈B} ϕ(b, t)} = T`, and
• for every `i` there is `t̃ ∈ T` with `ϕ(bᵢ, t̃) > max_{b≠bᵢ} ϕ(b, t̃)`.
"The minimal optimal menu" is a minimal optimal menu of (MP) (unique under Assumptions 1 and 2).
The standing assumptions of Section 2 are in force. -/
theorem corollary_4 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (M : Finset (Bundle n)) :
    IsMinimalOptimalMenuMP tlo thi f v M ↔
      {t | t ∈ (typeSpace tlo thi) ∧ ∃ b ∈ M, IsVirtualMaximizer tlo thi f v b t} = (typeSpace tlo thi) ∧
        ∀ b ∈ M, ∃ t ∈ (typeSpace tlo thi), ∀ b' : Bundle n, b' ≠ b → virtualValue tlo thi f v b' t < virtualValue tlo thi f v b t := by sorry

end ConstructiveBundling
