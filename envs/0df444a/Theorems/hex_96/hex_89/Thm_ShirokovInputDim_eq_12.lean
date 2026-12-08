-- Prove2me | Theorems.hex_96.hex_89.Thm_ShirokovInputDim_eq_12
-- name    : ShirokovInputDim.eq_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:27.599351+00:00
-- url     : https://prove2.me/theorems/968935d5-ba19-58da-ad53-4c3dd026822d
-- title:
--   Eq. (12) — $I(A:B|C)_\omega\le2\min\{H(\omega_A),H(\omega_B),H(\omega_{AC}),H(\omega_{BC})\}$
-- statement:
--   For every state $\omega$ of an arbitrary tripartite system $ABC$ (all systems separable, possibly infinite-dimensional),
--   $$I(A:B|C)_\omega\le2\min\{H(\omega_A),H(\omega_B),H(\omega_{AC}),H(\omega_{BC})\}$$
--   in $[0,+\infty]$. Here $I(A:B|C)$ is the conditional mutual information (9) and $H$ the von Neumann entropy.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - encoding: I(A:B|C)_ω, H(·) with values in [0, +∞] → published qcmi on registers A × (B × C) and extendedEntropyNats, compared in ℝ≥0∞; reason: the same values, +∞ included; register order is a labelling
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Eq. (12), p. 5

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_77.hex_22.Def_QAlgorithms_Papers_Independent_Frontier18_P07
import Definitions.hex_fb.hex_f2.Def_QAlgorithms_Papers_Independent_Frontier18_P08
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Frontier18.P07 (extendedEntropyNats)
open QAlgorithms.Papers.Independent.Frontier18.P08 (partialTraceFirst partialTraceSecond)
open QAlgorithms.Papers.Independent.Renew46.P08 (qcmi countableMarginalAC)

/-- Eq. (12) (arXiv:1604.00568v1, p. 5). For every state `ω` of an arbitrary tripartite system
`ABC` (registers ordered `A × (B × C)`, all separable, possibly infinite-dimensional),
`I(A:B|C)_ω ≤ 2 min {H(ω_A), H(ω_B), H(ω_AC), H(ω_BC)}`, in `[0, +∞]`; `I(A:B|C)` is the
conditional mutual information (9) and `H` the von Neumann entropy (nats). -/
theorem eq_12 {A B C : Type} [Countable A] [Countable B] [Countable C]
    (ω : State (A × (B × C))) :
    qcmi ω.coefficients ≤
      2 * min (min (extendedEntropyNats (partialTraceSecond ω.coefficients))
                   (extendedEntropyNats (partialTraceSecond (partialTraceFirst ω.coefficients))))
              (min (extendedEntropyNats (countableMarginalAC ω.coefficients))
                   (extendedEntropyNats (partialTraceFirst ω.coefficients))) := by sorry

end ShirokovInputDim
