-- Prove2me | Theorems.hex_7d.hex_91.Thm_GirthBethe_Sharp_shannon_add_compEntropy
-- name    : GirthBethe.Sharp.shannon_add_compEntropy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:14:51.086416+00:00
-- url     : https://prove2.me/theorems/7d9120c3-8cfc-5b1b-9424-0014a3a81a6e
-- title:
--   $H(q)+H_c(q)=\sum_i h(q_i)$
-- statement:
--   For a real vector $q=(q_1,\dots,q_d)$, let
--
--   $$H(q)=-\sum_i q_i\log q_i,\qquad H_c(q)=-\sum_i (1-q_i)\log(1-q_i)$$
--
--   be the entropy functional and the complementary entropy functional (Definition 2.1), and let $h(t)=-t\log t-(1-t)\log(1-t)$ be the binary entropy function. Then
--
--   $$H(q)+H_c(q)=\sum_{i=1}^d h(q_i).$$
--
--   This identity explains the name 'complementary entropy functional'. Note that $H_c$ is not in general the entropy of a probability distribution, because $\sum_i(1-q_i)=d-1$ when $q\in\Delta_d$.
--
--   **Formalization Note** $h$ is Mathlib's `Real.binEntropy`; logarithms use the convention $\log 0=0$.
-- source:
--   Jain–Dong, Optimal girth-dependent bounds for the Bethe approximation of the permanent (STOC 2027 submission #705), §2.1, Remark 2.2, p. 6.

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals

open Finset

namespace GirthBethe.Sharp

/-- Remark 2.2: `H(q) + Hc(q) = ∑ᵢ h(qᵢ)` with `h` the binary entropy function. -/
theorem shannon_add_compEntropy {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    shannon q + compEntropy q = ∑ i, Real.binEntropy (q i) := by sorry

end GirthBethe.Sharp
