-- Prove2me | Theorems.hex_ac.hex_62.Thm_P2M_GlobalTheory_RamGalDVR_isSeparable_of_natCast_finrank_ne_zero__891d41baad70
-- name    : P2M_GlobalTheory_RamGalDVR_isSeparable_of_natCast_finrank_ne_zero__891d41baad70
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:53.881111+00:00
-- url     : https://prove2.me/theorems/ac62a14e-1661-438b-a1a9-4c2e46ec7631
-- title:
--   P2 M Global Theory Ram Gal DVR is Separable of nat Cast finrank ne zero  891d41baad70: P2 M Global Theory Ram Gal DVR is Separable of nat Cast finrank ne zero  891d41baad70
-- statement:
--   The P2 M Global Theory Ram Gal DVR is Separable of nat Cast finrank ne zero  891d41baad70 construction uses the P2 M Global Theory Ram Gal DVR is Separable of nat Cast finrank ne zero  891d41baad70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationIdxDvdOfGaloisDegreeDvdUnitDvr.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationIdxDvdOfGaloisDegreeDvdUnitDvr.lean#L7-L27

import Mathlib
import Definitions.hex_99.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIdxDvdOfGaloisDegreeDvdUnitDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.RamGalDVR

theorem P2M_GlobalTheory_RamGalDVR_isSeparable_of_natCast_finrank_ne_zero__891d41baad70 {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (h : (Module.finrank F E : F) ≠ 0) : Algebra.IsSeparable F E := by sorry

alias «GlobalTheory».«RamGalDVR».«isSeparable_of_natCast_finrank_ne_zero'» := P2M_GlobalTheory_RamGalDVR_isSeparable_of_natCast_finrank_ne_zero__891d41baad70
