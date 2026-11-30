-- Prove2me | Theorems.hex_c1.hex_78.Thm_UpperTheory_V_Z_Sym_Wt_invT_invT
-- name    : UpperTheory.V.Z.Sym.Wt.invT_invT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:30:03.59534+00:00
-- url     : https://prove2.me/theorems/c1789e3f-4e8d-4de7-a3ed-09150e629662
-- title:
--   Wt: inv T inv T
-- statement:
--   The Wt construction uses the inv T inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/RepGApply.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/RepGApply.lean#L25-L26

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

theorem UpperTheory.V.Z.Sym.Wt.invT_invT {R : Type} [CommRing R] {d : ℕ} (g : GL (Fin d) R) : invT R d (invT R d g) = g := by sorry
