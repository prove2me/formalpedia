-- Prove2me | Theorems.hex_99.hex_7b.Thm_IdentifyControl_SCX_gadget_encoder
-- name    : IdentifyControl.SCX.gadget_encoder
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:01:20.317484+00:00
-- url     : https://prove2.me/theorems/997b4403-c860-54d4-8cec-f071a86ef61f
-- title:
--   The Set Cover reduction of Theorem 6.2 runs in polynomial time
-- statement:
--   The construction of $X$ from a Set Cover instance in the proof of Theorem 6.2 can be computed in polynomial time. There is a polynomial-time computable map $G$ from words over $\{0, 1, \#\}$ to words over $\{0, 1, 2\}$ such that for every Set Cover instance $I$,
--
--   $$
--   G(\langle I \rangle) = \langle J_I \rangle ,
--   $$
--
--   where $\langle I\rangle$ is the code of $I$ and $\langle J_I\rangle$ is the code of the explicitly listed instance $J_I$ of the identifying set problem. The code of $I$ is the number of points in unary, then each set as its characteristic vector. The code of $J_I$ is the number of arcs, the number of vectors, and each vector of $X$ as a bit string.
--
--   This is the polynomial-time half of the reduction from Set Cover to minimum identifying sets.
--
--   **Formalization Note** Polynomial time is the published `CookPvsNP.PolyTimeComputable`. Set Cover instances and codes are `SetCoverThreshold.SetCover.SCInstance` and `SCInstance.encode` (alphabet `Option Bool`); $J_I$ is `gadgetInst I`, with code `ExplicitInst.enc` over `Sym = Fin 3`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 18 (PDF 19): "Given an instance of Set Cover ... we construct the following set X"

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_45.hex_41.Def_IdentifyControl_SetCoverGadget

set_option autoImplicit false

namespace IdentifyControl.SCX

open SetCoverThreshold.SetCover

theorem gadget_encoder : ∃ G : List (Option Bool) → List Sym, CookPvsNP.PolyTimeComputable G ∧
    ∀ I : SCInstance, G I.encode = (gadgetInst I).enc := by sorry

end IdentifyControl.SCX
