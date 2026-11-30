-- Prove2me | Theorems.hex_8a.hex_bc.Thm_GlobalTheory_FrameReadHw_prod_steps
-- name    : GlobalTheory.FrameReadHw.prod_steps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:36:00.354904+00:00
-- url     : https://prove2.me/theorems/8abce244-9a38-5710-bcac-6f9b76d9163e
-- title:
--   Frame Read Hw: prod steps
-- statement:
--   The Frame Read Hw construction uses the prod steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L109-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L109-L159

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameReadHw
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
variable {R : Type} [CommRing R]

theorem GlobalTheory.FrameReadHw.prod_steps {n : ℕ} (L : ℕ → R) (hL : L 0 = 1) (A B : ℕ → ℕ) (hA : Antitone A) (hB : Antitone B)
    (hAn : A n = 0) (hBn : B n = 0) (s : ℤ) (lam : DomWeight n)
    (hw : ∀ i : Fin n, lam.w i = s + A i - B (n - 1 - i)) :
    (∏ i ∈ Finset.range n, L (i + 1) ^ (A i - A (i + 1))) *
      ∏ i ∈ Finset.range n, (L n ^ i * L (n - 1 - i)) ^ (B i - B (i + 1)) =
    L n ^ (((∑ i ∈ Finset.range n, B i : ℕ) : ℤ) + lam.detShift - s).toNat *
      ∏ i : Fin n, L (i + 1) ^ (lam.natW i - Formalism.GradedWeylDivisibility.nuNext lam.natW i) := by sorry
