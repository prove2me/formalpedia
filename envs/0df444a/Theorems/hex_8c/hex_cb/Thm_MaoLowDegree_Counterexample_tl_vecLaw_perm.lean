-- Prove2me | Theorems.hex_8c.hex_cb.Thm_MaoLowDegree_Counterexample_tl_vecLaw_perm
-- name    : MaoLowDegree.Counterexample.tl_vecLaw_perm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:31.812081+00:00
-- url     : https://prove2.me/theorems/8ccb67d4-ce8d-487f-8cb9-3ad729e413e8
-- title:
--   The planted law is invariant under vertex relabeling
-- statement:
--   For all vertex vectors $v$, the planted law with uniform alternating form and uniform vertex relabeling is invariant under every permutation of the vertices.
--
--   Relabeling by $\tau$ replaces the uniform permutation $\pi$ by $\tau\circ\pi$, which is again uniform.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, §2.2 p.10

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_vecLaw_perm {n K : ℕ} (v : Fin n → Vec K) :
    PermutationInvariant (vecLaw v) := by sorry

end MaoLowDegree.Counterexample
