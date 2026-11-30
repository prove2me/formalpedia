-- Prove2me | Theorems.hex_bd.hex_32.Thm_GlobalTheory_TameCharDet_eq_of_pow_eq_one_of_val_lt
-- name    : GlobalTheory.TameCharDet.eq_of_pow_eq_one_of_val_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:07:35.185294+00:00
-- url     : https://prove2.me/theorems/bd320ce5-b9fd-5182-a3ea-279cdc755bd7
-- title:
--   Tame Char Det: eq of pow eq one of val lt
-- statement:
--   The Tame Char Det construction uses the eq of pow eq one of val lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfPowEqOneOfValLt.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfPowEqOneOfValLt.lean#L11-L20

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRootEqOne
import Definitions.hex_b3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfPowEqOneOfValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.TameCharDet
open scoped Pointwise

theorem GlobalTheory.TameCharDet.eq_of_pow_eq_one_of_val_lt {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (n : ℕ)
    (hn : ¬ A.valuation (n : Ω) < 1) {ξ ξ' : Ω} (h : ξ ^ n = 1) (h' : ξ' ^ n = 1)
    (hlt : A.valuation (ξ - ξ') < 1) : ξ = ξ' := by sorry
