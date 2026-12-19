-- Prove2me | Theorems.hex_9c.hex_bb.Thm_GlobalTheory_KZ_Cmp_PrimChar_exists_root_close
-- name    : GlobalTheory.KZ.Cmp.PrimChar.exists_root_close
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:59:05.152311+00:00
-- url     : https://prove2.me/theorems/9cbb2a58-e61b-5fb6-aa51-2b210b19e3ac
-- title:
--   Prim Char: exists root close
-- statement:
--   The Prim Char construction uses the exists root close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPrimitiveCharacterTwist.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPrimitiveCharacterTwist.lean#L35-L48

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_79.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPowSubPowLtOneOfUltra
import Definitions.hex_03.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveCharacterTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Cmp GlobalTheory.KZ.Cmp.PrimChar
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KZ.Cmp.PrimChar.exists_root_close {x : Qbar l} {n : ℕ} (hn : n ≠ 0) (h : ‖x ^ n - 1‖ < 1) :
    ∃ w : Qbar l, w ^ n = 1 ∧ ‖w - x‖ < 1 := by sorry
