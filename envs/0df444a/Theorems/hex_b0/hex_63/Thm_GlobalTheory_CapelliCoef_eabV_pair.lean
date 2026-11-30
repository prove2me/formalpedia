-- Prove2me | Theorems.hex_b0.hex_63.Thm_GlobalTheory_CapelliCoef_eabV_pair
-- name    : GlobalTheory.CapelliCoef.eabV_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:18:38.382949+00:00
-- url     : https://prove2.me/theorems/b0633838-0d1d-5d52-a748-c4e6692dcd7d
-- title:
--   Capelli Coef: eab V pair
-- statement:
--   The Capelli Coef construction uses the eab V pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CapelliOperatorOnUnitaryCoefficientEqDerived.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CapelliOperatorOnUnitaryCoefficientEqDerived.lean#L13-L20

import Mathlib
import Definitions.hex_a3.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_Smooth
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVecUnitaryModule
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.SmoothVecMod
noncomputable section
open GlobalTheory GlobalTheory.CapelliCoef
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CapelliCoef.eabV_pair {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (L : E →L[ℂ] E') {f : Matrix (Fin n) (Fin n) ℂ → E} (hf : SmoothOnGV ε f) (a b : Fin n)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    L (EabV ε a b f g) = EabV ε a b (fun x => L (f x)) g := by sorry
