-- Prove2me | Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HSShort_DetHom_sum_single_eq_cnt
-- name    : GlobalTheory.HSShort.DetHom.sum_single_eq_cnt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:55:35.897534+00:00
-- url     : https://prove2.me/theorems/7db84b4d-812a-5fb5-ab73-1f523a3b012c
-- title:
--   Det Hom: sum single eq cnt
-- statement:
--   The Det Hom construction uses the sum single eq cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetIsMultiHomogeneous.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetIsMultiHomogeneous.lean#L85-L94

import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_5a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetIsMultiHomogeneous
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
noncomputable section
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.DetHom

theorem GlobalTheory.HSShort.DetHom.sum_single_eq_cnt {B t : ℕ} (β : Fin t → Fin B) :
    (∑ i, (Pi.single (β i) 1 : Fin B → ℕ)) = cnt β := by sorry
