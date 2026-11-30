-- Prove2me | Theorems.hex_bf.hex_03.Thm_MassDataLevelSSteps_parabolic_preserves_isotropic
-- name    : MassDataLevelSSteps.parabolic_preserves_isotropic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:59:08.936201+00:00
-- url     : https://prove2.me/theorems/bf036a91-5426-542d-8c59-a4f450309145
-- title:
--   Mass Data Level SSteps: parabolic preserves isotropic
-- statement:
--   The Mass Data Level SSteps construction uses the parabolic preserves isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/ParabolicPreservesIsotropic.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/ParabolicPreservesIsotropic.lean#L17-L27

import Mathlib
import Definitions.hex_ca.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviComp
import Definitions.hex_9f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ParabolicPreservesIsotropic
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

theorem MassDataLevelSSteps.parabolic_preserves_isotropic {s : HA R σ J} (hs : s ∈ Ssub R σ J P) {x : Fin n → R ⊗[F] E}
    (hx : x ∈ spanR (F := F) R P.e Set.univ) : lin R σ J s x ∈ spanR (F := F) R P.e Set.univ := by sorry
