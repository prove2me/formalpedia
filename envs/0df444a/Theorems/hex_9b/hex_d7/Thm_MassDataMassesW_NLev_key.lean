-- Prove2me | Theorems.hex_9b.hex_d7.Thm_MassDataMassesW_NLev_key
-- name    : MassDataMassesW.NLev.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:18:13.344403+00:00
-- url     : https://prove2.me/theorems/9bd7dbdc-0721-5d96-b04b-4c692180e7f1
-- title:
--   NLev: key
-- statement:
--   The NLev construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FmatInvMul.lean#L116-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FmatInvMul.lean#L116-L152

import Mathlib
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Definitions.hex_47.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FmatInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MassDataMassesW MassDataMassesW.NLev
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)

theorem MassDataMassesW.NLev.key {c d : ℕ} (hfL : ∀ b, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • incl X.B.I (X.fR b) ∈ X.B.I.Lf)
    (hec : ∀ b, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.e0 b - incl X.B.I (X.eR b)) ∈ mL X.B.I X.B.g)
    {s : Set (Fin D.R.rS)} {w : VA X.B.I}
    (hw : w ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) ((fun b => incl X.B.I (X.eR b)) '' s))
    (hdw : (d : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • w ∈ X.B.I.Lf) :
    ((c * d * c : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • w ∈
      Submodule.span (IntAf X.B.I.F X.B.I.E) (X.e0 '' s) ⊔ mL X.B.I X.B.g := by sorry
