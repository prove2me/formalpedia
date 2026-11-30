-- Prove2me | Theorems.hex_58.hex_db.Thm_PI_UnitaryGroupMassFormula_CntFormula_pi_sum
-- name    : PI.UnitaryGroupMassFormula.CntFormula.pi_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:01:11.621292+00:00
-- url     : https://prove2.me/theorems/58db0b34-062d-4463-9786-5962cd506501
-- title:
--   Cnt Formula: pi sum
-- statement:
--   The Cnt Formula construction uses the pi sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramIff.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramIff.lean#L44-L50

import Mathlib
import Definitions.hex_e4.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MemSmulLatCoord
import Definitions.hex_2a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S
open Classical ValuativeRel
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]

theorem PI.UnitaryGroupMassFormula.CntFormula.pi_sum (e : E ≃ₐ[F] F × F) {n : ℕ} (π : V ≃+ (Fin n → F) × (Fin n → F))
    (hπa : ∀ (a : E) (x : V), π (a • x) = ((e a).1 • (π x).1, (e a).2 • (π x).2))
    {ι : Type} [Fintype ι] (v : ι → V) (c : ι → E) :
    π (∑ i, c i • v i) = (∑ i, (e (c i)).1 • (π (v i)).1, ∑ i, (e (c i)).2 • (π (v i)).2) := by sorry
