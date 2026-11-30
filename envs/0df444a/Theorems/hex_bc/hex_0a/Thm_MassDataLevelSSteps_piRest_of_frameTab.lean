-- Prove2me | Theorems.hex_bc.hex_0a.Thm_MassDataLevelSSteps_piRest_of_frameTab
-- name    : MassDataLevelSSteps.piRest_of_frameTab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:57.3084+00:00
-- url     : https://prove2.me/theorems/bc0aa391-1ce4-5660-b5b3-c58aadcce8cc
-- title:
--   Mass Data Level SSteps: pi Rest of frame Tab
-- statement:
--   The Mass Data Level SSteps construction uses the pi Rest of frame Tab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LeviComp.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LeviComp.lean#L121-L124

import Mathlib
import Definitions.hex_ff.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviRat
import Definitions.hex_ca.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable {r : ℕ} (P : Frame E n r) (c : R ⊗[F] E)
variable {P c} {T : F}

theorem MassDataLevelSSteps.piRest_of_frameTab (ht : FrameTab (σ := σ) (J := J) P c T) :
    piRest (σ := σ) (J := J) P c (ratV (F := F) R P.z) = ratV (F := F) R P.z := by sorry
