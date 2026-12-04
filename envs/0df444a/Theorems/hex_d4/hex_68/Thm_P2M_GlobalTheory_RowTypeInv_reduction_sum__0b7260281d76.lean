-- Prove2me | Theorems.hex_d4.hex_68.Thm_P2M_GlobalTheory_RowTypeInv_reduction_sum__0b7260281d76
-- name    : P2M_GlobalTheory_RowTypeInv_reduction_sum__0b7260281d76
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:04.915146+00:00
-- url     : https://prove2.me/theorems/d468c2b7-5c6f-521b-8ed2-09b2887251fa
-- title:
--   P2 M Global Theory Row Type Inv reduction sum  0b7260281d76: P2 M Global Theory Row Type Inv reduction sum  0b7260281d76
-- statement:
--   The P2 M Global Theory Row Type Inv reduction sum  0b7260281d76 construction uses the P2 M Global Theory Row Type Inv reduction sum  0b7260281d76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L88-L94

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem P2M_GlobalTheory_RowTypeInv_reduction_sum__0b7260281d76 {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i, IntAt P (f i)) :
    redP P (∑ i ∈ s, f i) = ∑ i ∈ s, redP P (f i) := by sorry

alias «GlobalTheory».«RowTypeInv».«reduction_sum₂» := P2M_GlobalTheory_RowTypeInv_reduction_sum__0b7260281d76
