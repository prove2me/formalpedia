-- Prove2me | Theorems.hex_94.hex_7c.Thm_NetworkEquilibriumCLS_LinearNash_Diss_encoder_poly
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.encoder_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:19.55388+00:00
-- url     : https://prove2.me/theorems/947cb98b-4e4f-4743-967f-66f43671f390
-- title:
--   The instance map $D\mapsto\mathrm{compile}(G_C)$ of Theorem 4.4.2 is polynomial-time
-- statement:
--   There is a polynomial-time computable function $f$ on bit strings (`CookPvsNP.PolyTimeComputable`) such that for every well-formed normal-form NOR circuit $D$,
--   $$f(\mathrm{enc}(D))=\mathrm{enc}\big(\mathrm{compile}(G_C)\big),$$
--   where $G_C=$ `dissNet D` is the biased network of Theorem 4.4.2 and `compileW` is its compilation into a weighted Max-Cut instance. Here `encNor` encodes the circuit and `encCut` the weight matrix.
--
--   All weights of $G_C$ have polynomially many bits: the scales are nested multiples of totals of polynomially many edges, and the gate factors are $2^{12i-2}$ and $4^{K}$. So the construction of p.98–106 is a polynomial-time map.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2 (printed pp.98–106): the graph $G_C$ is constructed in polynomial time

import Mathlib
import Definitions.hex_e1.hex_1e.Def_NetworkEquilibriumCLS_LinearNash_DissNet
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

theorem NetworkEquilibriumCLS.LinearNash.Diss.encoder_poly :
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ D : NetworkEquilibriumCLS.LinearNash.NorCkt, D.WF →
        f (NetworkEquilibriumCLS.LinearNash.encNor D) =
          NetworkEquilibriumCLS.LinearNash.encCut (NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).compileW := by sorry
