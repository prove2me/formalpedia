-- Prove2me | Theorems.hex_cc.hex_9e.Thm_P2M_GlobalTheory_HeckeUNormInv_emod_inv__f25e9865ec4c
-- name    : P2M_GlobalTheory_HeckeUNormInv_emod_inv__f25e9865ec4c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:29.371696+00:00
-- url     : https://prove2.me/theorems/cc9edaf4-0e6a-4744-9d19-4f4e14454a4d
-- title:
--   P2 M Global Theory Hecke UNorm Inv emod inv  f25e9865ec4c: P2 M Global Theory Hecke UNorm Inv emod inv  f25e9865ec4c
-- statement:
--   The P2 M Global Theory Hecke UNorm Inv emod inv  f25e9865ec4c construction uses the P2 M Global Theory Hecke UNorm Inv emod inv  f25e9865ec4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeNormGamma1PrimePowInvariant.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeNormGamma1PrimePowInvariant.lean#L68-L72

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

theorem P2M_GlobalTheory_HeckeUNormInv_emod_inv__f25e9865ec4c (b : ℤ) {l : ℕ} (hl : 0 < l) (a : ℕ) (ha : a < l) :
    ((b + ((((a : ℤ) - b) % (l : ℤ)).toNat : ℤ)) % (l : ℤ)).toNat = a := by sorry

alias «GlobalTheory».«HeckeUNormInv».«emod_inv'» := P2M_GlobalTheory_HeckeUNormInv_emod_inv__f25e9865ec4c
