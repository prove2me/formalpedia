-- Prove2me | Theorems.hex_c0.hex_a1.Thm_GlobalTheory_HSShortDiv_eval_aeval_lastSubst
-- name    : GlobalTheory.HSShortDiv.eval_aeval_lastSubst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:55:34.819161+00:00
-- url     : https://prove2.me/theorems/c0a1aa32-9b02-5e75-b239-585b9e04a4e6
-- title:
--   HSShort Div: eval aeval last Subst
-- statement:
--   The HSShort Div construction uses the eval aeval last Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdOfSpecialisations.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdOfSpecialisations.lean#L15-L23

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

theorem GlobalTheory.HSShortDiv.eval_aeval_lastSubst (l₀ : Fin N → F) (x : Fin (D + 1) × Fin N → F)
    (f : MvPolynomial (Fin (D + 1) × Fin N) F) :
    eval x (aeval (lastSubst l₀) f) = eval (fun p => if p.1 = Fin.last D then l₀ p.2 else x p) f := by sorry
