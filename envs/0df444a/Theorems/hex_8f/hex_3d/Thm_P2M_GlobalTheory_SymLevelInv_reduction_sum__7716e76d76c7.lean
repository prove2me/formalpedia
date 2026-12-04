-- Prove2me | Theorems.hex_8f.hex_3d.Thm_P2M_GlobalTheory_SymLevelInv_reduction_sum__7716e76d76c7
-- name    : P2M_GlobalTheory_SymLevelInv_reduction_sum__7716e76d76c7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:17:42.73481+00:00
-- url     : https://prove2.me/theorems/8f3da949-d222-522a-8b24-7556b34a7a32
-- title:
--   P2 M Global Theory Sym Level Inv reduction sum  7716e76d76c7: P2 M Global Theory Sym Level Inv reduction sum  7716e76d76c7
-- statement:
--   The P2 M Global Theory Sym Level Inv reduction sum  7716e76d76c7 construction uses the P2 M Global Theory Sym Level Inv reduction sum  7716e76d76c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L40-L49

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem P2M_GlobalTheory_SymLevelInv_reduction_sum__7716e76d76c7 {ι : Type} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, IntAt P (f i)) :
    redP P (∑ i ∈ s, f i) = ∑ i ∈ s, redP P (f i) := by sorry

alias «GlobalTheory».«SymLevelInv».«reduction_sum₂» := P2M_GlobalTheory_SymLevelInv_reduction_sum__7716e76d76c7
