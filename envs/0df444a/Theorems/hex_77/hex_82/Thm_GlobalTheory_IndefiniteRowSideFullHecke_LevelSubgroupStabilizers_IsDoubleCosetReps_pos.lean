-- Prove2me | Theorems.hex_77.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelSubgroupStabilizers_IsDoubleCosetReps_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers.IsDoubleCosetReps.pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:40:22.819546+00:00
-- url     : https://prove2.me/theorems/7782c8da-8c37-5754-88d8-65fa4aa70165
-- title:
--   Is Double Coset Reps: pos
-- statement:
--   The Is Double Coset Reps construction uses the pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/DoubleCosetDecomposition.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/DoubleCosetDecomposition.lean#L60-L63

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_57.hex_25.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_DoubleCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers
open NumberField Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers.IsDoubleCosetReps.pos {K : Subgroup (HA (AF F) σ J)} {n : ℕ} {g : Fin n → HA (AF F) σ J}
    (h : IsDoubleCosetReps σ J K g) : 0 < n := by sorry
