-- Prove2me | Theorems.hex_a9.hex_0d.Thm_UpperTheory_V_Z_Sym_Tf_Vg_indep
-- name    : UpperTheory.V.Z.Sym.Tf.Vg_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:06.909384+00:00
-- url     : https://prove2.me/theorems/a90d7f31-7602-575d-a2c2-44a74e1a18d1
-- title:
--   Tf: Vg indep
-- statement:
--   The Tf construction uses the Vg indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceNil.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceNil.lean#L75-L76

import Mathlib
import Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

theorem UpperTheory.V.Z.Sym.Tf.Vg_indep {u : Λ → End ℂ M} (hc : ∀ a b, Commute (u a) (u b)) : iSupIndep (Vg u) := by sorry
