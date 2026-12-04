-- Prove2me | Theorems.hex_4b.hex_0c.Thm_GlobalTheory_LamTie_nFun_add_one_lt_eExp_add_cen
-- name    : GlobalTheory.LamTie.nFun_add_one_lt_eExp_add_cen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:02:05.432207+00:00
-- url     : https://prove2.me/theorems/4b0ce5b0-3d26-535a-8700-05a5f27317b6
-- title:
--   Lam Tie: n Fun add one lt e Exp add cen
-- statement:
--   The Lam Tie construction uses the n Fun add one lt e Exp add cen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightExceedsCenterBound.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightExceedsCenterBound.lean#L43-L61

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_3c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightExceedsCenterBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTie
open GlobalTheory.SignedHC

theorem GlobalTheory.LamTie.nFun_add_one_lt_eExp_add_cen (D : D7) (j a : Fin D.R.m) (g : D.R.Psi) :
    (BlochKatoReduction.Gen.NFun D.R : ℚ) + 1 < eExp D j g + (GlobalTheory.Grid.cen D (D.eTau.symm g) (a.1 + 1) : ℚ) := by sorry
