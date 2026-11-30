-- Prove2me | Theorems.hex_6b.hex_4b.Thm_SoficGroups_KunExactActualSourceAmbientGenerators_sourceAmbientSymmetricGenerators_inv_mem
-- name    : SoficGroups.KunExactActualSourceAmbientGenerators.sourceAmbientSymmetricGenerators_inv_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:30.418361+00:00
-- url     : https://prove2.me/theorems/6b4bcba4-9e24-4800-8c02-77900fd808b6
-- title:
--   SoficGroups.KunExactActualSourceAmbientGenerators.sourceAmbientSymmetricGenerators_inv_mem
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunExactActualSourceAmbientGenerators
open SoficGroups.KunExactKazhdanGeneratorChange

theorem SoficGroups.KunExactActualSourceAmbientGenerators.sourceAmbientSymmetricGenerators_inv_mem
    (SΓ : Finset
      (SoficGroups.prefixElementaryGroup SoficGroups.alphaPrefixCode))
    (g : SoficGroups.prefixElementaryGroup SoficGroups.ninePrefixCode)
    (hg : g ∈ sourceAmbientSymmetricGenerators SΓ) :
    g⁻¹ ∈ sourceAmbientSymmetricGenerators SΓ := by sorry
