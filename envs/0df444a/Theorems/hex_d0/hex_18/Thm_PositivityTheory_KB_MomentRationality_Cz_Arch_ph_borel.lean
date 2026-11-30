-- Prove2me | Theorems.hex_d0.hex_18.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_borel
-- name    : PositivityTheory.KB.MomentRationality.Cz.Arch.ph_borel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:26:19.191744+00:00
-- url     : https://prove2.me/theorems/d018b2da-bc01-5568-b281-cefebe834696
-- title:
--   Arch: ph borel
-- statement:
--   The Arch construction uses the ph borel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/PhMemUnitary.lean#L167-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/PhMemUnitary.lean#L167-L201

import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets
import Definitions.hex_25.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_PhMemUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Arch
open PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.Cz.Arch.ph_borel {w : InfinitePlace L} (hw : w.IsComplex) {b : AdelicGLn.AdelicGL L N}
    (hB : b ∈ Reduction.adelicBorel) {M0 : ℝ}
    (hb : ∀ i j : Fin N,
      ‖((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖ ≤ M0 ∧
        ‖((Reduction.infAt w b⁻¹ : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖ ≤ M0) :
    (ph hw ((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion)).BlockTriangular id ∧
      (∀ i j, ‖ph hw ((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖ ≤
        M0 + 1) ∧
      ∀ i, (M0 + 1)⁻¹ ≤ ‖ph hw ((Reduction.infAt w b : GL (Fin N) w.Completion) :
        Matrix (Fin N) (Fin N) w.Completion) i i‖ := by sorry
