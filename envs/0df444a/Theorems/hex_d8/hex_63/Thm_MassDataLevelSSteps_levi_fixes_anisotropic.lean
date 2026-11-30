-- Prove2me | Theorems.hex_d8.hex_63.Thm_MassDataLevelSSteps_levi_fixes_anisotropic
-- name    : MassDataLevelSSteps.levi_fixes_anisotropic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:54.258681+00:00
-- url     : https://prove2.me/theorems/d86359c2-1b48-54bf-9533-219f6fe7fd1c
-- title:
--   Mass Data Level SSteps: levi fixes anisotropic
-- statement:
--   The Mass Data Level SSteps construction uses the levi fixes anisotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LeviFixesAnisotropic.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LeviFixesAnisotropic.lean#L29-L33

import Mathlib
import Definitions.hex_9f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ParabolicPreservesIsotropic
import Definitions.hex_c5.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviFixesAnisotropic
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
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {P : Frame E n r} {c : R ⊗[F] E} {T : F}

theorem MassDataLevelSSteps.levi_fixes_anisotropic (ht : FrameTab (σ := σ) (J := J) P c T) (s : HA R σ J) :
    Lh P c s (ratV (F := F) R P.z) = ratV (F := F) R P.z := by sorry
