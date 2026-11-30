-- Prove2me | Theorems.hex_b8.hex_71.Thm_UpperTheory_V_Z_Sym_Wt_thG_apply
-- name    : UpperTheory.V.Z.Sym.Wt.thG_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:53.980052+00:00
-- url     : https://prove2.me/theorems/b871b449-3604-54aa-991e-618f9dd1eb03
-- title:
--   Wt: th G apply
-- statement:
--   The Wt construction uses the th G apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/RepGApply.lean#L146-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/RepGApply.lean#L146-L146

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
variable {I : Type} {d : ℕ}
variable [Fintype I]

theorem UpperTheory.V.Z.Sym.Wt.thG_apply (j : ℕ) (P : VG I j) (S : I → Bool) : thG I j P S = sg S • swp 3 (dg j S) (P S) := by sorry
