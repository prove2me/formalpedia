-- Prove2me | Theorems.hex_88.hex_7e.Thm_GlobalTheory_AlcMult_count_roots_linProd
-- name    : GlobalTheory.AlcMult.count_roots_linProd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:13:43.52881+00:00
-- url     : https://prove2.me/theorems/887e0dc3-89ba-5095-8741-a920a2ea11d6
-- title:
--   Alc Mult: count roots lin Prod
-- statement:
--   The Alc Mult construction uses the count roots lin Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ResidueMultisetEqOfShiftedSeriesEq.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ResidueMultisetEqOfShiftedSeriesEq.lean#L39-L48

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ResidueMultisetEqOfShiftedSeriesEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.AlcMult
open Polynomial

theorem GlobalTheory.AlcMult.count_roots_linProd {k : Type} [Field k] [DecidableEq k] {ι : Type} [Fintype ι] (a : ι → k) (y : k)
    (hy : y ≠ 0) :
    Multiset.count y⁻¹ (linProd a).roots = (Finset.univ.filter fun i => a i = y).card := by sorry
