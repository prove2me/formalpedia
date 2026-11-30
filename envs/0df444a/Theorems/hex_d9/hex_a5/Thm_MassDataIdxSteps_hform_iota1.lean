-- Prove2me | Theorems.hex_d9.hex_a5.Thm_MassDataIdxSteps_hform_iota1
-- name    : MassDataIdxSteps.hform_iota1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:55.329219+00:00
-- url     : https://prove2.me/theorems/d9a56242-f528-4b4a-8fc1-220e69253faf
-- title:
--   Mass Data Idx Steps: hform iota1
-- statement:
--   The Mass Data Idx Steps construction uses the hform iota1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FirstEmbeddingAlgebraMap.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FirstEmbeddingAlgebraMap.lean#L24-L29

import Mathlib
import Definitions.hex_73.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_DenomHolds
import Definitions.hex_51.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstEmbeddingAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem MassDataIdxSteps.hform_iota1 (hθ : IsSplitEquiv X p θ) (l x : Fin X.B.I.n → X.B.I.E) :
    iota1 X p θ (Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J l x) =
      (fun j => iota2 X p θ (l j)) ⬝ᵥ (J1 X p θ *ᵥ fun j => iota1 X p θ (x j)) := by sorry
