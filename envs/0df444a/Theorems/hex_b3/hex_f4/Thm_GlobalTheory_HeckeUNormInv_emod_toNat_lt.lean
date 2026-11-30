-- Prove2me | Theorems.hex_b3.hex_f4.Thm_GlobalTheory_HeckeUNormInv_emod_toNat_lt
-- name    : GlobalTheory.HeckeUNormInv.emod_toNat_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:40:15.573845+00:00
-- url     : https://prove2.me/theorems/b3f408a2-0063-4c45-a42c-cdca61d8bb7c
-- title:
--   Hecke UNorm Inv: emod to Nat lt
-- statement:
--   The Hecke UNorm Inv construction uses the emod to Nat lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeNormGamma1PrimePowInvariant.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeNormGamma1PrimePowInvariant.lean#L57-L60

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_c0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeNormGamma1PrimePowInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeUNormInv

theorem GlobalTheory.HeckeUNormInv.emod_toNat_lt (x : ℤ) {l : ℕ} (hl : 0 < l) : (x % (l : ℤ)).toNat < l := by sorry
