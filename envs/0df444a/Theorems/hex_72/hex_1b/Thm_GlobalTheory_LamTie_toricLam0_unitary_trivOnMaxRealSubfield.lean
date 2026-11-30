-- Prove2me | Theorems.hex_72.hex_1b.Thm_GlobalTheory_LamTie_toricLam0_unitary_trivOnMaxRealSubfield
-- name    : GlobalTheory.LamTie.toricLam0_unitary_trivOnMaxRealSubfield
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:24:28.289347+00:00
-- url     : https://prove2.me/theorems/721bd199-aecc-51bb-a459-e53b909bc49d
-- title:
--   Lam Tie: toric Lam0 unitary triv On Max Real Subfield
-- statement:
--   The Lam Tie construction uses the toric Lam0 unitary triv On Max Real Subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToricLam0UnitaryTrivOnMaxRealSubfield.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToricLam0UnitaryTrivOnMaxRealSubfield.lean#L14-L19

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_ff.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0UnitaryTrivOnMaxRealSubfield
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

theorem GlobalTheory.LamTie.toricLam0_unitary_trivOnMaxRealSubfield : ∀ (D : D7) (Z : LamDat D), Z.Ok → ∀ (l : ℕ) (j a : Fin D.R.m),
    (Z.lam0 l j a).IsUnitary ∧ TrivOnF (Z.lam0 l j a) := by sorry
