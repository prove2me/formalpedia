-- Prove2me | Theorems.hex_75.hex_24.Thm_GlobalTheory_LieCovol_eqMat_injective
-- name    : GlobalTheory.LieCovol.eqMat_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:48.119395+00:00
-- url     : https://prove2.me/theorems/75241fe9-3a63-5fe2-9367-4da63af3c87b
-- title:
--   Lie Covol: eq Mat injective
-- statement:
--   The Lie Covol construction uses the eq Mat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L492-L539
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L492-L539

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

theorem GlobalTheory.LieCovol.eqMat_injective (hU : IsUpUni U) (hR : ∀ q ∈ R, q.1 < q.2)
    (hc : ∀ x, x ∈ lieU Z ↔ ∀ i j, (i, j) ∉ R → (U * x * U⁻¹) i j = 0) :
    Function.Injective (eqMat Z (coRoots R)).mulVec := by sorry
