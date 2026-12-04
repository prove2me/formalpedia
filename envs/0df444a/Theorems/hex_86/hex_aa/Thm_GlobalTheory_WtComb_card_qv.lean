-- Prove2me | Theorems.hex_86.hex_aa.Thm_GlobalTheory_WtComb_card_qv
-- name    : GlobalTheory.WtComb.card_qv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:04:01.988425+00:00
-- url     : https://prove2.me/theorems/86aae587-8cc7-537c-982e-53df1463aaab
-- title:
--   Wt Comb: card qv
-- statement:
--   The Wt Comb construction uses the card qv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftWeightParamEqInfinitesimalCharacterOfHalfInt.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftWeightParamEqInfinitesimalCharacterOfHalfInt.lean#L99-L102

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_a2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftWeightParamEqInfinitesimalCharacterOfHalfInt
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.WtComb

theorem GlobalTheory.WtComb.card_qv (R : Ranks) (h : HCParam R) (j : Fin R.m) : Multiset.card (qv R h j) = R.nV := by sorry
