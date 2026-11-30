-- Prove2me | Theorems.hex_99.hex_7b.Thm_MassDataIdxSteps_first_raising_mem_equivariant
-- name    : MassDataIdxSteps.first_raising_mem_equivariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:58:47.050606+00:00
-- url     : https://prove2.me/theorems/997bc29d-c64b-4522-826b-1019a6e39a99
-- title:
--   Mass Data Idx Steps: first raising mem equivariant
-- statement:
--   The Mass Data Idx Steps construction uses the first raising mem equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FirstRaisingMemEquivariant.lean#L33-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FirstRaisingMemEquivariant.lean#L33-L58

import Mathlib
import Definitions.hex_a1.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatFreeHolds
import Definitions.hex_65.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstRaisingMemEquivariant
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
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem MassDataIdxSteps.first_raising_mem_equivariant (h : UnitElt X p θ) (l : Fin X.B.I.n → X.B.I.E) (hl : l ∈ X.B.I.L) :
    (fun j => θ.symm (iota1 X p θ (l j), 0)) ∈
      latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := by sorry
