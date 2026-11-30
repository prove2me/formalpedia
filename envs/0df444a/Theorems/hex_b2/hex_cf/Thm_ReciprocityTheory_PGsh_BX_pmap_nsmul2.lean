-- Prove2me | Theorems.hex_b2.hex_cf.Thm_ReciprocityTheory_PGsh_BX_pmap_nsmul2
-- name    : ReciprocityTheory.PGsh.BX.pmap_nsmul2
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:25:24.207745+00:00
-- url     : https://prove2.me/theorems/b2cf32f4-61be-41a9-aead-499099e455a7
-- title:
--   BX: pmap nsmul2
-- statement:
--   The BX construction uses the pmap nsmul2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/InstAddCommMonoidFibreFst.lean#L218-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/InstAddCommMonoidFibreFst.lean#L218-L225

import Definitions.hex_e9.hex_c0.Def_ReciprocityTheory_DualLattices_SqZeroOfSpan
import Definitions.hex_36.hex_a9.Def_ReciprocityTheory_DualLattices_InstAddCommMonoidFibreFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
open ReciprocityTheory.PGsh.BX
variable (B : BX R₀) {R : LAlg R₀}

theorem ReciprocityTheory.PGsh.BX.pmap_nsmul2 {S : LAlg R₀} (f : LHom R S) {x y : B.G R} (u : B.P R x y) (n : ℕ) :
    HEq (B.pmap f (B.nsmul2 u n)) (B.nsmul2 (B.pmap f u) n) := by sorry
