-- Prove2me | Theorems.hex_c1.hex_1b.Thm_ssc_d1_port_owner
-- name    : ssc_d1_port_owner
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:26.72069+00:00
-- url     : https://prove2.me/theorems/c11b0f79-003a-51f5-b87e-381b0a81498c
-- title:
--   An indexed edge's owner in an ordered port encoding
-- statement:
--   An edge's recovered owner is a vertex precisely when the edge belongs to that vertex's original port list. Each vertex has exactly as many owned edges as ports, even when the port order differs from the numerical edge order.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, packing into packets. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_19.hex_9a.Def_SscIncidences

theorem ssc_d1_port_owner {V M : ℕ} (port : Fin V → List (Fin M))
    (complete : ((List.finRange V).flatMap port).Perm (List.finRange M)) :
    (∀ v e, Ssc.D1.portOwner port complete e=v ↔ e∈port v) ∧
    ∀ v, (Finset.univ.filter (fun i => Ssc.D1.portOwner port complete i=v)).card=(port v).length := by sorry
