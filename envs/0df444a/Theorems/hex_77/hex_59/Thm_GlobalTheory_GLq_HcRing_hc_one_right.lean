-- Prove2me | Theorems.hex_77.hex_59.Thm_GlobalTheory_GLq_HcRing_hc_one_right
-- name    : GlobalTheory.GLq.HcRing.hc_one_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:23:27.333732+00:00
-- url     : https://prove2.me/theorems/7759a07a-60a6-46a9-a22f-54f032bcd4e6
-- title:
--   Hc Ring: hc one right
-- statement:
--   The Hc Ring construction uses the hc one right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionExteriorProductAssocComm.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionExteriorProductAssocComm.lean#L51-L57

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
import Definitions.hex_a1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlipSimilar
import Definitions.hex_d9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionExteriorProductAssocComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HcRing
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.HcRing.hc_one_right (a : ℕ) (α : Gn g a → ℂ) (hα : IsClass α) : hc a 0 α (fun _ => 1) a = α := by sorry
