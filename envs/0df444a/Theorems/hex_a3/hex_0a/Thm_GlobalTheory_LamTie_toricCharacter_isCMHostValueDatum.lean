-- Prove2me | Theorems.hex_a3.hex_0a.Thm_GlobalTheory_LamTie_toricCharacter_isCMHostValueDatum
-- name    : GlobalTheory.LamTie.toricCharacter_isCMHostValueDatum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:24:45.847134+00:00
-- url     : https://prove2.me/theorems/a30a6655-d350-56ad-a49b-521bf57b7548
-- title:
--   Lam Tie: toric Character is CMHost Value Datum
-- statement:
--   The Lam Tie construction uses the toric Character is CMHost Value Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToricCharacterIsCMHostValueDatum.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToricCharacterIsCMHostValueDatum.lean#L14-L27

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_9f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseCondOfSplitPrimesStatement
import Definitions.hex_17.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitsInCMFieldPlaceBelowOfCompletelySplitStatement
import Definitions.hex_e5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateEmbeddingIsCMTypeSqrtMinusDStatement
import Definitions.hex_9c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0HasInfinityTypeConjRatioStatement
import Definitions.hex_cb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LamConductorExponentStatement
import Definitions.hex_9c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0UnitaryTrivOnMaxRealSubfieldStatement
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricCharacterIsCMHostValueDatum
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

theorem GlobalTheory.LamTie.toricCharacter_isCMHostValueDatum : ∀ (D : D7) (Z : LamDat D), Z.Ok → ∀ (l : ℕ) (j a : Fin D.R.m) (s : ℕ), 1 ≤ s → (s : ℤ) ≤ (BlochKatoReduction.Gen.NFun D.R : ℤ) + 1 → IsHostDatum D.host (phi D.host) s (Z.kap j a s) (cond0 D.host Z.w0) (Z.lam0 l j a) := by sorry
