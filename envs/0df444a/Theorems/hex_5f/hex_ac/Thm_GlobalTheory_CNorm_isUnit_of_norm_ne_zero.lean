-- Prove2me | Theorems.hex_5f.hex_ac.Thm_GlobalTheory_CNorm_isUnit_of_norm_ne_zero
-- name    : GlobalTheory.CNorm.isUnit_of_norm_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:26.799798+00:00
-- url     : https://prove2.me/theorems/5facb5ac-b503-4e43-8fb4-4726dc4f6601
-- title:
--   CNorm: is Unit of norm ne zero
-- statement:
--   The CNorm construction uses the is Unit of norm ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemUnitsLocalKummerNormsOfBaseChangeNorm.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemUnitsLocalKummerNormsOfBaseChangeNorm.lean#L9-L15

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_KummerGalois
import Definitions.hex_56.hex_96.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemUnitsLocalKummerNormsOfBaseChangeNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.isUnit_of_norm_ne_zero {L A : Type} [Field L] [CommRing A] [Algebra L A]
    [Module.Finite L A] (y : A) (h : Algebra.norm L y ≠ 0) : IsUnit y := by sorry
