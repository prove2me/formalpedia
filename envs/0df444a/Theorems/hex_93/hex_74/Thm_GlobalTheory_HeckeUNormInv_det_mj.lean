-- Prove2me | Theorems.hex_93.hex_74.Thm_GlobalTheory_HeckeUNormInv_det_mj
-- name    : GlobalTheory.HeckeUNormInv.det_mj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:15.908894+00:00
-- url     : https://prove2.me/theorems/9374b958-3c1f-486a-8250-2225c2b5f6fd
-- title:
--   Hecke UNorm Inv: det mj
-- statement:
--   The Hecke UNorm Inv construction uses the det mj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeNormGamma1PrimePowInvariant.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeNormGamma1PrimePowInvariant.lean#L18-L19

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

theorem GlobalTheory.HeckeUNormInv.det_mj (j l : ℤ) (hl : 0 < l) : 0 < (!![1, j; 0, l] : Matrix (Fin 2) (Fin 2) ℤ).det := by sorry
