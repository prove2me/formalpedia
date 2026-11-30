-- Prove2me | Theorems.hex_70.hex_b2.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_posIdele
-- name    : PositivityTheory.KB.MomentRationality.Cz.Arch.ph_posIdele
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:26:47.606535+00:00
-- url     : https://prove2.me/theorems/70b277ee-35ef-57f1-b7e7-9843383381c9
-- title:
--   Arch: ph pos Idele
-- statement:
--   The Arch construction uses the ph pos Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/PhMemUnitary.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/PhMemUnitary.lean#L73-L92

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

theorem PositivityTheory.KB.MomentRationality.Cz.Arch.ph_posIdele {w : InfinitePlace L} (hw : w.IsComplex) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) :
    ph hw ((Reduction.infAt w (Reduction.diagUnits N fun i => Reduction.posIdele (K := L) (r i) (hr i)) :
      GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) =
        diagonal fun i => ((r i : ℝ) : ℂ) := by sorry
