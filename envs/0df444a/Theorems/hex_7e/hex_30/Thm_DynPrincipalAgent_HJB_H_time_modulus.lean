-- Prove2me | Theorems.hex_7e.hex_30.Thm_DynPrincipalAgent_HJB_H_time_modulus
-- name    : DynPrincipalAgent.HJB.H_time_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:14:50.326668+00:00
-- url     : https://prove2.me/theorems/7e305f34-81f3-5667-bfcd-420987997330
-- title:
--   $|H(\theta;s,z)-H(\theta;s',z)|\le\rho(|s-s'|)$
-- statement:
--   Let Assumption 2.2 hold. For a type $\theta$, times $s,s'\in[0,T]$ and every $z\in\mathbb R$,
--   $$
--   \big|H(\theta;s,z)-H(\theta;s',z)\big|\le\rho\big(|s-s'|\big),
--   $$
--   where $H(\theta;s,z)=zI^h(\theta;s,z)-h(\theta;s,I^h(\theta;s,z))=\sup_\alpha[\alpha z-h(\theta;s,\alpha)]$ is the agent's Hamiltonian (2.11)–(2.12) and $\rho$ is the modulus of Assumption 2.2 (iii).
--
--   The Hamiltonian inherits the time-regularity of the cost $h$, uniformly in $z$. This is one of the two facts behind (4.27) in the proof of Proposition 4.2 (ii); the other is the same modulus for $f$. Both are needed whenever the time argument of the coefficients is shifted.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 3, p. 25, (4.23) and (4.27): "by Assumption 2.2 (iii) and (2.12), one can easily see that |X̂^x_s − X^x_s| ≤ 2Tρ(δ), 0 ≤ s ≤ T − δ"; H as in (2.11)-(2.12), p. 9.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem H_time_modulus {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (hs' : s' ∈ Icc (0:ℝ) M.T)
    (z : ℝ) : |M.H θ s z - M.H θ s' z| ≤ M.ρ |s - s'| := by sorry
end DynPrincipalAgent.HJB
