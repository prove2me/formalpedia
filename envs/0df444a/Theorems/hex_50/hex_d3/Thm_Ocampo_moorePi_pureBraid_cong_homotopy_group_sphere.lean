-- Prove2me | Theorems.hex_50.hex_d3.Thm_Ocampo_moorePi_pureBraid_cong_homotopy_group_sphere
-- name    : Ocampo.moorePi_pureBraid_cong_homotopy_group_sphere
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T09:46:26.191326+00:00
-- url     : https://prove2.me/theorems/50d30819-3fa4-5d2d-a118-e1f1303ccad8
-- title:
--   Teorema 3.1.8 (2): $\pi_n(P(S^2)) \cong \pi_n(S^2)$ for $n \ge 4$
-- statement:
--   Teorema 3.1.8 (Teorema 7), part 2, p. 83 of the thesis.
--
--   Let $n$ be a natural number with $n \ge 4$, and let $q_0 \in F_{n+2}(S^2)$ be a base configuration of $n + 2$ distinct ordered points of the $2$-sphere. Then
--
--   $$\pi_n\bigl(P(S^2)\bigr) \;=\; \mathrm{Brun}_{n+1}(S^2)\,\big/\,d_0\bigl(Q^1\mathrm{Brun}_{n+2}(S^2)\bigr) \;\cong\; \pi_n(S^2),$$
--
--   where $P(S^2) = \{P_r(S^2)\}_{r \ge 1}$ is the $\Delta$-group formed by the pure braid groups of the sphere with the face homomorphisms $d_j$, $\pi_n(P(S^2))$ is its $n$-th Moore homotopy group (Example 3.1.1, equation (3.4), p. 76), and $\pi_n(S^2)$ is the $n$-th homotopy group of the $2$-sphere at the base point $(1,0,0)$.
--
--   Again the isomorphism is stated as `Nonempty (A ≃* B)`: some group isomorphism exists.
--
--   **Formalization Note.** The instance-implicit hypothesis `[Nonempty (Fin n)]` is a technical consequence of $4 \le n$ needed for the group structure of $\pi_n$; the platform elaborates with `autoImplicit false`.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Teorema 3.1.8 (Teorema 7), part 2 ($n \ge 4$ for $M = S^2$), p. 83; uses Example 3.1.1, equation (3.4), p. 76.

import Mathlib
import Definitions.hex_a8.hex_79.Def_Ocampo_Surfaces
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
import Definitions.hex_58.hex_69.Def_Ocampo_Brunnian
import Definitions.hex_25.hex_3d.Def_Ocampo_QuasiBrunnian
import Definitions.hex_75.hex_9e.Def_Ocampo_MoorePiPureBraid

namespace Ocampo

open scoped Topology

theorem moorePi_pureBraid_cong_homotopy_group_sphere (n : ℕ) (hn : 4 ≤ n)
    (q₀ : OrderedConfiguration (n + 2) Sphere2) [Nonempty (Fin n)] :
    Nonempty (MoorePiPureBraid n Sphere2 q₀ ≃* π_ n Sphere2 sphere2Base) := by
  sorry

end Ocampo
