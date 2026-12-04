-- Prove2me | Theorems.hex_c6.hex_b1.Thm_StandardModelLagrangian_mixing_matrix_unitary
-- name    : StandardModelLagrangian.mixing_matrix_unitary
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T13:42:16.119618+00:00
-- url     : https://prove2.me/theorems/c6b1a8de-179a-5846-a8e7-dd57c213164f
-- title:
--   Unitarity of the standard mixing parameterization (eq. (25))
-- statement:
--   Eq. (25): the standard parameterization `paramV δ s₁₂ s₁₃ s₂₃` of a quark- or lepton-mixing matrix, built from the phase $\delta$ and the sines $s_{12}, s_{13}, s_{23}$ via $c_j = \sqrt{1 - s_j^2}$, is a unitary matrix, $\mathtt{paramV}^\dagger\,\mathtt{paramV} = \mathbb{1}$, whenever the sines are real with $|s_{12}|, |s_{13}|, |s_{23}| \le 1$ (so that $c_j$ is real). This underlies the source's statement that the CKM matrix $V^q$ and the PMNS matrix $V^l$ are unitary.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eq. (25);

import Mathlib
import Definitions.hex_7c.hex_34.Def_StandardModelLagrangian_Mass

namespace StandardModelLagrangian

open scoped Matrix

/-- The parameterization of eq. (25) yields a unitary mixing matrix
(the `V^q` and `V^l` of the source are unitary), for real sines with
`|s₁₂|, |s₁₃|, |s₂₃| ≤ 1` so that `c_j = √(1 - s_j²)` is real. -/
theorem mixing_matrix_unitary (δ s12 s13 s23 : ℝ)
    (h12 : |s12| ≤ 1) (h13 : |s13| ≤ 1) (h23 : |s23| ≤ 1) :
    star (paramV δ s12 s13 s23) * paramV δ s12 s13 s23 = 1 := by
  sorry

end StandardModelLagrangian
