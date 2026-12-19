-- Prove2me | Theorems.hex_98.hex_b9.Thm_GlobalTheory_KZ_Cmp_PrimChar_norm_natCast_sub_lt_one
-- name    : GlobalTheory.KZ.Cmp.PrimChar.norm_natCast_sub_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:06:21.937631+00:00
-- url     : https://prove2.me/theorems/98b9dc21-e474-5dd4-800f-d33367714fc8
-- title:
--   Prim Char: norm nat Cast sub lt one
-- statement:
--   The Prim Char construction uses the norm nat Cast sub lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPrimitiveCharacterTwist.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPrimitiveCharacterTwist.lean#L25-L33

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_79.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPowSubPowLtOneOfUltra
import Definitions.hex_03.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveCharacterTwist
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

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

theorem GlobalTheory.KZ.Cmp.PrimChar.norm_natCast_sub_lt_one {a b : ℕ} (h : (a : ZMod l) = (b : ZMod l)) : ‖(a : Qbar l) - b‖ < 1 := by sorry
