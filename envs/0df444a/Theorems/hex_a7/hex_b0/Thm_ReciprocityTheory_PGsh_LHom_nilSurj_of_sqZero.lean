-- Prove2me | Theorems.hex_a7.hex_b0.Thm_ReciprocityTheory_PGsh_LHom_nilSurj_of_sqZero
-- name    : ReciprocityTheory.PGsh.LHom.nilSurj_of_sqZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:05:44.126355+00:00
-- url     : https://prove2.me/theorems/a7b04e7b-7d3c-4c35-90cf-f8f90c8bd3eb
-- title:
--   LHom: nil Surj of sq Zero
-- statement:
--   The LHom construction uses the nil Surj of sq Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/NilSurjOfSqZero.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/NilSurjOfSqZero.lean#L24-L24

import Definitions.hex_b5.hex_b3.Def_ReciprocityTheory_DualLattices_ModuliPointsState
import Definitions.hex_8a.hex_41.Def_ReciprocityTheory_DualLattices_NilSurjOfSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]

theorem ReciprocityTheory.PGsh.LHom.nilSurj_of_sqZero {R S : LAlg R₀} {π : LHom R S} (h : π.SqZero) : π.NilSurj := by sorry
