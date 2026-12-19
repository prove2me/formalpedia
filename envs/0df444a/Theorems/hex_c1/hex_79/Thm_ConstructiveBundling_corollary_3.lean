-- Prove2me | Theorems.hex_c1.hex_79.Thm_ConstructiveBundling_corollary_3
-- name    : ConstructiveBundling.corollary_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:53.089703+00:00
-- url     : https://prove2.me/theorems/c179af00-4805-5d66-906b-8725862a2d87
-- title:
--   Corollary 3 — minimal optimal menus by argmax sets
-- statement:
--   Under Assumption 1, $M = \{b_1,\dots,b_m\}$ is a minimal optimal menu of (MP) if and only if (i) $\{t \mid \exists b_i \in M,\ b_i \in \arg\max_{b \in B} \varphi(b,t)\} = T$; (ii) for every $i$, $S_i := \{t \mid b_i \in \arg\max_{b \in B}\varphi(b,t)\} \ne \emptyset$; (iii) for every $i$, $\bigcup_{j \ne i} (S_i \cap S_j) \ne S_i$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: "is a (the) minimal optimal menu" → IsMinimalOptimalMenuMP M (of problem (MP)); reason: the corollaries of Online Appendix K.3 are about the monopolist's problem (proofs via Theorems 1, 2)
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Corollary 3, OA p. 19, PDF p. 65

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope

namespace ConstructiveBundling

/-- **Corollary 3** (arXiv:2502.07863v4, Corollary 3, OA p. 19). Under Assumption 1, `{b₁, …, b_m}` is a
minimal optimal menu (of problem (MP)) if and only if
• `{t | ∃ bᵢ ∈ {b₁, …, b_m}, bᵢ ∈ argmax_{b∈B} ϕ(b, t)} = T`;
• for every `i`, `{t | bᵢ ∈ argmax_{b∈B} ϕ(b, t)} ≠ ∅`;
• for every `i`, `⋃_{j≠i} [{t | bᵢ ∈ argmax ϕ(·, t)} ∩ {t | b_j ∈ argmax ϕ(·, t)}] ≠ {t | bᵢ ∈ argmax ϕ(·, t)}`.
The standing assumptions of Section 2 are in force. -/
theorem corollary_3 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v)
    (M : Finset (Bundle n)) :
    IsMinimalOptimalMenuMP tlo thi f v M ↔
      {t | t ∈ (typeSpace tlo thi) ∧ ∃ b ∈ M, IsVirtualMaximizer tlo thi f v b t} = (typeSpace tlo thi) ∧
        (∀ b ∈ M, ({t | t ∈ (typeSpace tlo thi) ∧ IsVirtualMaximizer tlo thi f v b t}).Nonempty) ∧
        ∀ b ∈ M, (⋃ b' ∈ M, ⋃ (_ : b' ≠ b), ({t | t ∈ (typeSpace tlo thi) ∧ IsVirtualMaximizer tlo thi f v b t} ∩ {t | t ∈ (typeSpace tlo thi) ∧ IsVirtualMaximizer tlo thi f v b' t})) ≠ {t | t ∈ (typeSpace tlo thi) ∧ IsVirtualMaximizer tlo thi f v b t} := by sorry

end ConstructiveBundling
