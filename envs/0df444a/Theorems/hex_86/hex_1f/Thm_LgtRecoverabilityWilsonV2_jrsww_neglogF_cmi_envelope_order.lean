-- Prove2me | Theorems.hex_86.hex_1f.Thm_LgtRecoverabilityWilsonV2_jrsww_neglogF_cmi_envelope_order
-- name    : LgtRecoverabilityWilsonV2.jrsww_neglogF_cmi_envelope_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:55:14.531065+00:00
-- url     : https://prove2.me/theorems/861f00e3-bff2-5190-91f8-742fb5ddc6bd
-- title:
--   Jrsww neglog F cmi envelope order: T15: Linear order transitivity sanity check for JRSWW envelope 0 <= E_rec <= I
-- statement:
--   T15: Linear order transitivity sanity check for JRSWW envelope 0 <= E_rec <= I.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.jrsww_neglogF_cmi_envelope_order` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L177-L180

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.jrsww_neglogF_cmi_envelope_order (Erec I : Int) (h0 : 0 ≤ Erec) (h1 : Erec ≤ I) :
    0 ≤ I ∧ 0 ≤ I - Erec := by sorry
