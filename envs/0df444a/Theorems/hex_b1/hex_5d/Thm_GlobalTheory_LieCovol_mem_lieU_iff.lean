-- Prove2me | Theorems.hex_b1.hex_5d.Thm_GlobalTheory_LieCovol_mem_lieU_iff
-- name    : GlobalTheory.LieCovol.mem_lieU_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:51:17.788117+00:00
-- url     : https://prove2.me/theorems/b15db5cb-0948-5e7f-a0c9-7d82feb600a3
-- title:
--   Lie Covol: mem lie U iff
-- statement:
--   The Lie Covol construction uses the mem lie U iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L456-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L456-L490

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}
variable {Z U : Matrix (Fin N) (Fin N) K} {R : Finset (Fin N × Fin N)}

theorem GlobalTheory.LieCovol.mem_lieU_iff (hR : ∀ q ∈ R, q.1 < q.2) {x : Matrix (Fin N) (Fin N) K} (hx : StrUp x) :
    x ∈ lieU Z ↔ eqMat Z R *ᵥ (fun q : R => x q.1.1 q.1.2) +
      eqMat Z (coRoots R) *ᵥ (fun q : coRoots R => x q.1.1 q.1.2) = 0 := by sorry
