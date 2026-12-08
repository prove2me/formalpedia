-- Prove2me | Theorems.hex_b8.hex_2e.Thm_RenyiNonaddAllP_proposition_B_1
-- name    : RenyiNonaddAllP.proposition_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:06.460614+00:00
-- url     : https://prove2.me/theorems/b82ea9eb-9a48-52d3-85a3-224254072c3d
-- title:
--   Proposition B.1: $\min_{K_{k,t}}S_p\circ\mathcal E_{k,r}=\log\binom kr-\frac{2p(1-t)}{trk^2}+O(k^{-5/2})$
-- statement:
--   For every fixed $t\in(0,1)$, $p\in(0,\infty)$ and integer $r\ge1$, as $k\to\infty$,
--   $$\min_{\sigma\in K_{k,t}}S_p(\mathcal E_{k,r}(\sigma))=\log\binom kr-\frac{2p(1-t)}{trk^2}+O_{p,r,t}(k^{-5/2}),\qquad(107)$$
--   and in particular (r = 1) $\min_{\sigma\in K_{k,t}}S_p(\sigma)=\log k-\frac{2p(1-t)}{tk^2}+O_{p,t}(k^{-5/2})$.
--
--   Differences from the source:
--   - encoding: E_{k,r} : M_k → B(A^asym_{k,r}), dim A^asym = C(k,r) → antisymChannel k r X = (k/C(k,r)) Π (X ⊗ I^{⊗(r−1)}) Π as a k^r × k^r matrix on (C^k)^{⊗r} (indices Fin r → Fin k), supported on A^asym; reason: the source identifies B(A_ℓ) with operators Y = Π Y Π (Appendix B, p. 20); the extra eigenvalues are 0 and contribute nothing to S_p for p > 0
--   - encoding: min_{σ ∈ K_{k,t}} (a minimum) → sInf of the image (minK / sInf); reason: the set is compact and nonempty for 0 < t < 1 and the function is continuous, so the infimum is the attained minimum; values are bounded below by 0
--   - encoding: Λ_{k,t} = {u/Σu : u ∈ D_{k,t}} → Lam k t requires Σ_i u_i > 0; reason: the quotient is undefined at Σu = 0; for t > 1/k² no u ∈ D_{k,t} has Σu = 0, so nothing is removed in the paper's range; asymptotic statements only see large k
--   - encoding: O_{p,r,t}(k^{-5/2}) as k → ∞ with the other parameters fixed → Asymptotics.IsLittleO/IsBigO along atTop over k : ℕ against k ↦ (k:ℝ)^e (Real.rpow), inside ∀ over the fixed parameters; reason: standard Lean rendering; constants may depend on the fixed parameters, as in the source (subscripts p, r, t)
--   - encoding: "in particular, for r = 1" (E_{k,1} = id) → a second conjunct stated with minK p k t directly; reason: in the encoding E_{k,1} acts on Fin 1 → Fin k, so the r = 1 case is stated separately with the identity channel
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Proposition B.1, p. 18 (PDF 18)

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

/-- **Proposition B.1** (Entropy of the one-channel output body; arXiv:2607.15210v2, p. 18). For fixed
`t ∈ (0,1)`, `p ∈ (0,∞)`, `r ≥ 1`, as `k → ∞`,
`min_{σ ∈ K_{k,t}} S_p(E_{k,r}(σ)) = log C(k,r) − 2p(1−t)/(trk²) + O(k^{−5/2})` (107); in particular
`min_{σ ∈ K_{k,t}} S_p(σ) = log k − 2p(1−t)/(tk²) + O(k^{−5/2})`. -/
theorem proposition_B_1 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (p : ℝ) (hp : 0 < p)
    (r : ℕ) (hr : 1 ≤ r) :
    (fun k : ℕ => sInf ((fun σ => renyi p (antisymChannel k r σ)) '' Kkt k t)
        - (Real.log (k.choose r : ℝ) - 2 * p * (1 - t) / (t * (r : ℝ) * (k : ℝ) ^ 2)))
      =O[atTop] (fun k : ℕ => (k : ℝ) ^ (-(5 / 2) : ℝ)) ∧
    (fun k : ℕ => minK p k t - (Real.log (k : ℝ) - 2 * p * (1 - t) / (t * (k : ℝ) ^ 2)))
      =O[atTop] (fun k : ℕ => (k : ℝ) ^ (-(5 / 2) : ℝ)) := by sorry

end RenyiNonaddAllP
