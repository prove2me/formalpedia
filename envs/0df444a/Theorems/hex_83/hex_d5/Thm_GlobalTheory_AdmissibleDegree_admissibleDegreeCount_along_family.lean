-- Prove2me | Theorems.hex_83.hex_d5.Thm_GlobalTheory_AdmissibleDegree_admissibleDegreeCount_along_family
-- name    : GlobalTheory.AdmissibleDegree.admissibleDegreeCount_along_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:12:49.280138+00:00
-- url     : https://prove2.me/theorems/83d5ece8-878f-5f43-97a3-2756d9e04a4f
-- title:
--   Admissible Degree: admissible Degree Count along family
-- statement:
--   The Admissible Degree construction uses the admissible Degree Count along family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleDegreeCountAlongFamily.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleDegreeCountAlongFamily.lean#L63-L69

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_a6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuAbsPlaceFine
import Definitions.hex_97.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LossBoundNonneg
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.AdmissibleDegree
open Formalism.MainNotions.G GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds

theorem GlobalTheory.AdmissibleDegree.admissibleDegreeCount_along_family : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x →
    ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.DegreeCountBound (Fm.D x i) (Fm.L x i) C := by sorry
