-- Prove2me | Theorems.hex_6c.hex_ec.Thm_Ocampo_coKer_eta_cong_homotopy_group_sphere
-- name    : Ocampo.coKer_eta_cong_homotopy_group_sphere
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T09:45:45.712895+00:00
-- url     : https://prove2.me/theorems/6cecacd2-8cf6-5735-8f73-aad51699edcd
-- title:
--   Teorema 2.2.13 (3): $\mathrm{coKer}(\eta_k)$ on $S^2$ is a homotopy group of $S^2$
-- statement:
--   Teorema 2.2.13 (Teorema 6), part 3, p. 56 of the thesis.
--
--   Let $k, m$ be natural numbers with $1 \le k$ and $k + 5 \le m$ (equivalently $k \le m - 5$; the thesis states $k \ge 1$, $m \ge 3$ and $k \le m - 5$ when $M = S^2$), and let $p_0 \in F_m(S^2)$ be a base configuration of $m$ distinct ordered points of the $2$-sphere. Then
--
--   $$\mathrm{coKer}(\eta_k) \;=\; \mathrm{Brun}_{m-k}(S^2)\,\big/\,\eta_k\bigl(Q^k\mathrm{Brun}_m(S^2)\bigr) \;\cong\; \pi_{m-k-1}(S^2),$$
--
--   where $\mathrm{Brun}_{m-k}(S^2)$ is the Brunnian braid group of the sphere with $m-k$ strands, $Q^k\mathrm{Brun}_m(S^2)$ the quasi-Brunnian group of order $k$, $\eta_k : P_m(S^2) \to P_{m-k}(S^2)$ the homomorphism forgetting the first $k$ strands, and $\pi_{m-k-1}(S^2)$ the $(m-k-1)$-th homotopy group of the $2$-sphere at the base point $(1,0,0)$ — an abelian group, since $m - k - 1 \ge 4$.
--
--   The isomorphism is stated in the weakest stable form: the existence of a group isomorphism (`Nonempty (A ≃* B)`), so that a proof need not construct a canonical map.
--
--   **Formalization Note.** The instance-implicit hypothesis `[Nonempty (Fin (m - k - 1))]` is a technical consequence of $k + 5 \le m$, needed for Mathlib to exhibit the group structure of $\pi_{m-k-1}$; the platform elaborates with `autoImplicit false`, so every variable is declared explicitly.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Teorema 2.2.13 (Teorema 6), part 3, p. 56.

import Mathlib
import Definitions.hex_a8.hex_79.Def_Ocampo_Surfaces
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
import Definitions.hex_58.hex_69.Def_Ocampo_Brunnian
import Definitions.hex_25.hex_3d.Def_Ocampo_QuasiBrunnian
import Definitions.hex_d3.hex_f6.Def_Ocampo_CoKerEta

namespace Ocampo

open scoped Topology

theorem coKer_eta_cong_homotopy_group_sphere (k m : ℕ) (hk : 1 ≤ k)
    (hkm : k + 5 ≤ m) (p₀ : OrderedConfiguration m Sphere2)
    [Nonempty (Fin (m - k - 1))] :
    Nonempty (CoKerEta k m Sphere2 p₀ ≃* π_ (m - k - 1) Sphere2 sphere2Base) := by
  sorry

end Ocampo
