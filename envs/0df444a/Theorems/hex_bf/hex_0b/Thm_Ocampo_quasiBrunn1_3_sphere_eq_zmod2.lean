-- Prove2me | Theorems.hex_bf.hex_0b.Thm_Ocampo_quasiBrunn1_3_sphere_eq_zmod2
-- name    : Ocampo.quasiBrunn1_3_sphere_eq_zmod2
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T09:47:12.96009+00:00
-- url     : https://prove2.me/theorems/bf0b8609-e976-5256-9312-bfcab137baa1
-- title:
--   Proposição 2.2.10 (1): $Q^1\mathrm{Brun}_3(S^2) \cong \mathbb{Z}/2\mathbb{Z}$
-- statement:
--   Proposição 2.2.10, part 1, §2.2, p. 52 of the thesis.
--
--   For every base configuration $p_0 \in F_3(S^2)$ of three distinct ordered points of the sphere,
--
--   $$Q^1\mathrm{Brun}_3(S^2) \;\cong\; \mathbb{Z}/2\mathbb{Z}:$$
--
--   the quasi-Brunnian group of order $1$ with three strands — the intersection of the kernels of $d_1$ and $d_2$, i.e. the braids that become trivial as soon as either of the last two strands is forgotten — is a cyclic group of order two.
--
--   This is the lowest-dimensional instance of the sphere phenomenon measured by Teorema 2.2.13: on $S^2$ the quasi-Brunnian group collapses to a finite group, of order two, and it is the computation through which the torsion of the homotopy of $S^2$ enters the quasi-Brunnian filtration.
--
--   **Formalization Note.** Stated in the weakest stable form `Nonempty (↥(QuasiBrunnian 1 3 Sphere2 p₀) ≃* ZMod 2)`; `ZMod 2` is Mathlib's cyclic group of order two; no instance hypothesis on `Fin` is needed because the group is that of a subgroup, which Mathlib provides directly.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Proposição 2.2.10, part 1, §2.2, p. 52.

import Mathlib
import Definitions.hex_a8.hex_79.Def_Ocampo_Surfaces
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
import Definitions.hex_58.hex_69.Def_Ocampo_Brunnian
import Definitions.hex_25.hex_3d.Def_Ocampo_QuasiBrunnian

namespace Ocampo

theorem quasiBrunn1_3_sphere_eq_zmod2 (p₀ : OrderedConfiguration 3 Sphere2) :
    Nonempty (↥(QuasiBrunnian 1 3 Sphere2 p₀) ≃* ZMod 2) := by
  sorry

end Ocampo
