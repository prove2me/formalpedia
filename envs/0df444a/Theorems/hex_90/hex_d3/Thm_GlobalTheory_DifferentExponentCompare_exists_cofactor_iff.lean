-- Prove2me | Theorems.hex_90.hex_d3.Thm_GlobalTheory_DifferentExponentCompare_exists_cofactor_iff
-- name    : GlobalTheory.DifferentExponentCompare.exists_cofactor_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:16.317801+00:00
-- url     : https://prove2.me/theorems/90d3a5d6-b327-54cf-9889-5e343372e826
-- title:
--   Different Exponent Compare: exists cofactor iff
-- statement:
--   The Different Exponent Compare construction uses the exists cofactor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValuesOfDiscrFormula.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValuesOfDiscrFormula.lean#L15-L29

import Mathlib
import Definitions.hex_e8.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_DiffAtOddSt
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
import Definitions.hex_7a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuadraticFieldDiscPrimeThreeModFour
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuesOfDiscrFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid IntermediateField
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
open GlobalTheory GlobalTheory.DifferentExponentCompare
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.DifferentExponentCompare.exists_cofactor_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) :
    (∃ m : ℕ, ¬ ℓ ∣ m ∧ (discr E).natAbs = ℓ ^ a * m) ↔ padicValInt ℓ (discr E) = a := by sorry
