-- Prove2me | Theorems.hex_d9.hex_bb.Thm_IdentifyControl_SCX_gadget_decoder
-- name    : IdentifyControl.SCX.gadget_decoder
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:01:24.859357+00:00
-- url     : https://prove2.me/theorems/d9bb9084-7ac9-560b-bde0-1fb04108ee95
-- title:
--   Reading off $\lfloor |S| / \ell \rfloor$ in polynomial time (Theorem 6.2)
-- statement:
--   In the proof of Theorem 6.2, an identifying set $S$ for $X$ yields a set cover of size at most $|S|/\ell$, where $\ell = 2^{\lceil \log_2 n\rceil}$ and $n$ is the number of points. The value $\lfloor |S|/\ell \rfloor$ can be computed in polynomial time from the Set Cover instance and the incidence string of $S$.
--
--   Precisely, there is a polynomial-time computable map $D$ such that for every Set Cover instance $I$ with $n$ points and every bit string $y$,
--
--   $$
--   D\bigl(\langle I\rangle \,\#\, \langle y\rangle\bigr) = 1^{\lfloor c(y) / \ell \rfloor},
--   $$
--
--   where $c(y)$ is the number of ones in $y$, $\langle I\rangle \# \langle y\rangle$ is the tagged concatenation of the two codes, and the output is written in unary.
--
--   This turns an approximate identifying set into an approximate Set Cover value.
--
--   **Formalization Note** The input is the word produced by the published `CookPvsNP.polyTimeComputable_tagged_pair` from the code `SCInstance.encode` of $I$ and the code `encBits y` of $y$; the output is a list over `Unit`, matching the value form of `SetCoverThreshold.SetCover.ApproximableWithin`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 19 (PDF 20): "the set S_i := {T : e_{T,i} in S} is a set cover for each i ... By the pigeonhole principle, there is some i such that |S_i| <= ..."

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_45.hex_41.Def_IdentifyControl_SetCoverGadget

set_option autoImplicit false

namespace IdentifyControl.SCX

open SetCoverThreshold.SetCover

theorem gadget_decoder : ∃ D : List (Option (Option Bool ⊕ Sym)) → List Unit,
    CookPvsNP.PolyTimeComputable D ∧ ∀ (I : SCInstance) (y : List Bool),
      D (I.encode.map (some ∘ Sum.inl) ++ none :: (encBits y).map (some ∘ Sum.inr)) =
        List.replicate (y.count true / ll I.n) () := by sorry

end IdentifyControl.SCX
