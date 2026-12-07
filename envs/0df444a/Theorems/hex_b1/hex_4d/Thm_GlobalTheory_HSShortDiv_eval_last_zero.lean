-- Prove2me | Theorems.hex_b1.hex_4d.Thm_GlobalTheory_HSShortDiv_eval_last_zero
-- name    : GlobalTheory.HSShortDiv.eval_last_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:54:50.866854+00:00
-- url     : https://prove2.me/theorems/b14df2e0-ff3d-5361-b334-85c32bf3775f
-- title:
--   HSShort Div: eval last zero
-- statement:
--   The HSShort Div construction uses the eval last zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdOfSpecialisations.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdOfSpecialisations.lean#L33-L42

import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_19.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdOfSpecialisations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSShortDiv
variable {F : Type} [Field F] {D N : ℕ}

theorem GlobalTheory.HSShortDiv.eval_last_zero {δ : ℕ} (hδ : 1 ≤ δ) (f : MvPolynomial (Fin (D + 1) × Fin N) F)
    (hf : IsMultiHomogeneous (fun _ => δ) f) (x : Fin (D + 1) × Fin N → F) :
    eval (fun p => if p.1 = Fin.last D then 0 else x p) f = 0 := by sorry
