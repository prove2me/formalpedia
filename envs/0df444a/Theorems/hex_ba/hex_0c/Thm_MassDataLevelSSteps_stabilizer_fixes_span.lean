-- Prove2me | Theorems.hex_ba.hex_0c.Thm_MassDataLevelSSteps_stabilizer_fixes_span
-- name    : MassDataLevelSSteps.stabilizer_fixes_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:53:56.8554+00:00
-- url     : https://prove2.me/theorems/ba0c6b54-2918-59b6-b681-6b6748846222
-- title:
--   Mass Data Level SSteps: stabilizer fixes span
-- statement:
--   The Mass Data Level SSteps construction uses the stabilizer fixes span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/StabilizerPreservesComplement.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/StabilizerPreservesComplement.lean#L73-L82

import Mathlib
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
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

theorem MassDataLevelSSteps.stabilizer_fixes_span {r : ℕ} (P : Frame E n r) {h : HA R σ J} (hh : h ∈ Hsub R σ J P) (Y : Fin r → Fin n → E)
    (hY : ∀ a, lin R σ J h (ratV (F := F) R (Y a)) = ratV (F := F) R (Y a))
    (y : Fin n → R ⊗[F] E) (hy : y ∈ spanR (F := F) R Y Set.univ) : lin R σ J h y = y := by sorry
