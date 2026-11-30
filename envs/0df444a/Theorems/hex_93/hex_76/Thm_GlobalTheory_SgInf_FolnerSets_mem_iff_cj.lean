-- Prove2me | Theorems.hex_93.hex_76.Thm_GlobalTheory_SgInf_FolnerSets_mem_iff_cj
-- name    : GlobalTheory.SgInf.FolnerSets.mem_iff_cj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:52:54.332299+00:00
-- url     : https://prove2.me/theorems/937642b8-966f-574e-b053-be9c3d2af704
-- title:
--   Folner Sets: mem iff cj
-- statement:
--   The Folner Sets construction uses the mem iff cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsFolnerSequenceBessel.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsFolnerSequenceBessel.lean#L85-L90

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotentStatement
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
import Definitions.hex_ab.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FolnerSets
variable {k r : ℕ}

theorem GlobalTheory.SgInf.FolnerSets.mem_iff_cj {S : Set (Mat k r)} {a b : Mat k r} (hab : a * b = 1) (hba : b * a = 1)
    (h1 : ∀ s ∈ S, a * s * b ∈ S) (h2 : ∀ s ∈ S, b * s * a ∈ S) (x : Mt k r) :
    Matrix.of (cj a b hab hba x) ∈ S ↔ Matrix.of x ∈ S := by sorry
