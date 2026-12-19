-- Prove2me | Theorems.hex_58.hex_4f.Thm_CVQKD_VirtualSymmetry_eveBra_physicalEmbed_vec
-- name    : CVQKD.VirtualSymmetry.eveBra_physicalEmbed_vec
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:50.500745+00:00
-- url     : https://prove2.me/theorems/584fa0ef-7171-57c8-a1bd-dad17cc61a9d
-- title:
--   eve Bra physical Embed vec (VirtualSymmetry.MeasuredRecovery)
-- statement:
--   In the `CVQKD.VirtualSymmetry.MeasuredRecovery` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.eveBra_physicalEmbed_vec`) establishes the following result: The actual full optical bra of a finitely embedded physical vector is the fixed cutoff inclusion of the literal contracted canonical-copy vector.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 19 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.eveBra_physicalEmbed_vec` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.eveBra_physicalEmbed_vec (n K : ℕ) (x : Space (ABModes n)) (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) : eveBra x (physicalEveEquiv n (physicalEmbed n K (CVQKD.Purification.vec C))) = cutoffInclude (ABModes n) K (contractedVector (fun a : ABIndex n K => x a.val) C)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/MeasuredRecovery.lean#L22-L37

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt

noncomputable section
/-! The actual ordinary optical measurement intertwines the fixed copy
compression and the constructed physical recovery channel. The untruncated
physical-to-Eve equivalence is used throughout; only the canonical state is
proved to lie in the finite copy image. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem CVQKD.VirtualSymmetry.eveBra_physicalEmbed_vec (n K : ℕ) (x : Space (ABModes n))
    (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    eveBra x (physicalEveEquiv n (physicalEmbed n K (CVQKD.Purification.vec C))) =
      cutoffInclude (ABModes n) K (contractedVector (fun a : ABIndex n K => x a.val) C) := by sorry
