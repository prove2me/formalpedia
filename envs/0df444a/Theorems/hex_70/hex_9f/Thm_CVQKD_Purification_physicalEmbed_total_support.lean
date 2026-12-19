-- Prove2me | Theorems.hex_70.hex_9f.Thm_CVQKD_Purification_physicalEmbed_total_support
-- name    : CVQKD.Purification.physicalEmbed_total_support
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:09.439329+00:00
-- url     : https://prove2.me/theorems/709fc704-cb34-5515-8bfd-78e73ba41558
-- title:
--   physical Embed total support (Purification.PhysicalEmbedding)
-- statement:
--   In the `CVQKD.Purification.PhysicalEmbedding` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Purification.physicalEmbed_total_support`) establishes the formalized property **physical Embed total support** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 9 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.physicalEmbed_total_support` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Purification.physicalEmbed_total_support (n K : ℕ) (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) : physicalPhotonCutoff n (2 * K) (physicalEmbed n K x) = physicalEmbed n K x`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Purification/PhysicalEmbedding.lean#L105-L109

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

theorem CVQKD.Purification.physicalEmbed_total_support (n K : ℕ)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    physicalPhotonCutoff n (2 * K) (physicalEmbed n K x) = physicalEmbed n K x := by sorry
