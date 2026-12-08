-- Prove2me | Theorems.hex_a7.hex_64.Thm_RenyiNonaddAllP_proposition_B_2
-- name    : RenyiNonaddAllP.proposition_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:16.693359+00:00
-- url     : https://prove2.me/theorems/a764bdfc-6428-5a97-8bb9-3a98d44b64e0
-- title:
--   Proposition B.2: $S_p((\mathcal E_{k,r}\otimes\overline{\mathcal E}_{k,r})(Z_{k,t}))=2\log\binom kr-\frac{B_{p,r}(\gamma)}{k^2}+O(k^{-3})$
-- statement:
--   Let $Z_{k,t}=r_{k,t}\psi^+_k+(1-r_{k,t})I_{k^2}/k^2$. For every fixed $t\in(0,1)$, $p\in(0,\infty)$ and integer $r\ge1$, with $\gamma=(1-t)/t$, as $k\to\infty$
--   $$S_p\big((\mathcal E_{k,r}\otimes\overline{\mathcal E}_{k,r})(Z_{k,t})\big)=2\log\binom kr-\frac{B_{p,r}(\gamma)}{k^2}+O_{p,r,t}(k^{-3}),\qquad(109)$$
--   $B_{p,r}$ as in (53), with its continuous extension at $p=1$.
--
--   Differences from the source:
--   - encoding: E_{k,r} : M_k → B(A^asym_{k,r}), dim A^asym = C(k,r) → antisymChannel k r X = (k/C(k,r)) Π (X ⊗ I^{⊗(r−1)}) Π as a k^r × k^r matrix on (C^k)^{⊗r} (indices Fin r → Fin k), supported on A^asym; reason: the source identifies B(A_ℓ) with operators Y = Π Y Π (Appendix B, p. 20); the extra eigenvalues are 0 and contribute nothing to S_p for p > 0
--   - encoding: eigenvalues of a Hermitian matrix, S_p(ρ) = log Tr ρ^p/(1−p), S_1 = −Tr ρ log ρ → spec = real parts of the charpoly roots (with multiplicity); renyi p ρ = renyiM p (spec ρ) with Real.rpow and Real.negMulLog; reason: for Hermitian matrices the charpoly roots are the real eigenvalues with multiplicity; 0^p = 0 and 0 log 0 = 0 as in the source
--   - encoding: O_{p,r,t}(k^{-3}) as k → ∞ with the other parameters fixed → Asymptotics.IsLittleO/IsBigO along atTop over k : ℕ against k ↦ (k:ℝ)^e (Real.rpow), inside ∀ over the fixed parameters; reason: standard Lean rendering; constants may depend on the fixed parameters, as in the source (subscripts p, r, t)
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Proposition B.2, p. 19 (PDF 19)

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

/-- **Proposition B.2** (Entropy of the limiting Bell output; arXiv:2607.15210v2, p. 19). For fixed
`t ∈ (0,1)`, `p ∈ (0,∞)`, `r ≥ 1`, `γ = (1−t)/t`, as `k → ∞`,
`S_p((E_{k,r} ⊗ Ē_{k,r})(Z_{k,t})) = 2 log C(k,r) − B_{p,r}(γ)/k² + O(k⁻³)` (109). -/
theorem proposition_B_2 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (p : ℝ) (hp : 0 < p)
    (r : ℕ) (hr : 1 ≤ r) :
    (fun k : ℕ => renyi p (QFairEx.kronMap (antisymChannel k r) (conjChan (antisymChannel k r))
          (Zkt k t))
        - (2 * Real.log (k.choose r : ℝ) - Bpr p r ((1 - t) / t) / (k : ℝ) ^ 2))
      =O[atTop] (fun k : ℕ => (k : ℝ) ^ (-3 : ℝ)) := by sorry

end RenyiNonaddAllP
