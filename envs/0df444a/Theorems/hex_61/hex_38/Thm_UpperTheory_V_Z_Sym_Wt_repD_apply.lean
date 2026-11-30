-- Prove2me | Theorems.hex_61.hex_38.Thm_UpperTheory_V_Z_Sym_Wt_repD_apply
-- name    : UpperTheory.V.Z.Sym.Wt.repD_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:30:14.756793+00:00
-- url     : https://prove2.me/theorems/61385887-5338-49db-900a-d4b461f7b790
-- title:
--   Wt: rep D apply
-- statement:
--   The Wt construction uses the rep D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/RepGApply.lean#L168-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/RepGApply.lean#L168-L169

import Mathlib
import Definitions.hex_6c.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_RepGApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt

theorem UpperTheory.V.Z.Sym.Wt.repD_apply (I : Type) [Fintype I] (n : ℕ) (e : ℤ) (g : I → GL (Fin 2) ℂ) :
    repD I n e g = (detE 2 e g : ℂ) • mRep 2 _ g := by sorry
