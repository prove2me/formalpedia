-- Prove2me | Theorems.hex_98.hex_66.Thm_GlobalTheory_T_one_le_kap_and_lam0_hasInf
-- name    : GlobalTheory.T.one_le_kap_and_lam0_hasInf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:27.507009+00:00
-- url     : https://prove2.me/theorems/986606e6-5eec-5c05-8c24-c8429235469f
-- title:
--   T: one le kap and lam0 has Inf
-- statement:
--   The T construction uses the one le kap and lam0 has Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToricLam0HasInfinityTypeConjRatioStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToricLam0HasInfinityTypeConjRatioStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0HasInfinityTypeConjRatio
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_9c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0HasInfinityTypeConjRatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.one_le_kap_and_lam0_hasInf : ∀ (D : D7) (Z : LamDat D), Z.Ok → ∀ (l : ℕ) (j a : Fin D.R.m) (s : ℕ), (s : ℤ) ≤ (BlochKatoReduction.Gen.NFun D.R : ℤ) + 1 → (∀ g, 1 ≤ Z.kap j a s g) ∧ GlobalTheory.CMVal.HasInf (Z.lam0 l j a) (phi D.host) (fun g => (Z.kap j a s g : ℤ) + s) := by sorry
