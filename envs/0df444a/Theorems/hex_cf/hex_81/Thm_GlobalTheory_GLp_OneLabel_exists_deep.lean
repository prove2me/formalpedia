-- Prove2me | Theorems.hex_cf.hex_81.Thm_GlobalTheory_GLp_OneLabel_exists_deep
-- name    : GlobalTheory.GLp.OneLabel.exists_deep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:04:37.984492+00:00
-- url     : https://prove2.me/theorems/cf81660b-cd25-5c1e-b24c-c364d7eaf1b5
-- title:
--   One Label: exists deep
-- statement:
--   The One Label construction uses the exists deep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelUniqueOfIrreducible.lean#L227-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelUniqueOfIrreducible.lean#L227-L272

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_f6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariantStatement
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CartanDecomposition
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.OneLabel
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem GlobalTheory.GLp.OneLabel.exists_deep (a : Fin n → ℤ) : ∃ N : Subgroup (GL (Fin n) ℤ_[g]), N.FiniteIndex ∧ N.Normal ∧ ∀ k ∈ N,
    ∃ k' : GL (Fin n) ℤ_[g], red g n k' = 1 ∧ dg g a * inc g n k = inc g n k' * dg g a := by sorry
