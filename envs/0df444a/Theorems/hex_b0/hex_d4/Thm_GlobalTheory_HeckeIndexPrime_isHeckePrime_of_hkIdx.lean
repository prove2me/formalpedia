-- Prove2me | Theorems.hex_b0.hex_d4.Thm_GlobalTheory_HeckeIndexPrime_isHeckePrime_of_hkIdx
-- name    : GlobalTheory.HeckeIndexPrime.isHeckePrime_of_hkIdx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:13:16.438379+00:00
-- url     : https://prove2.me/theorems/b0d42fab-1c22-572a-817c-eebe5da765d9
-- title:
--   Hecke Index Prime: is Hecke Prime of hk Idx
-- statement:
--   The Hecke Index Prime construction uses the is Hecke Prime of hk Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitHeckePrimeOffLevelOfHeckeIndexPlace.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitHeckePrimeOffLevelOfHeckeIndexPlace.lean#L13-L26

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_00.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseEmbeddingReadingEvalAdelicFunction
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitHeckePrimeOffLevelOfHeckeIndexPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeckeIndexPrime

theorem GlobalTheory.HeckeIndexPrime.isHeckePrime_of_hkIdx : ∀ (D : D7) (T0 : CoreJ D), LawsJ T0 → ∀ (i : D.ntw.Tw) (k : ℕ) (P : PlE D.host),
    Formalism.MainNotions.IntegralHeckeForms.HkIdx (X := D.ntw) i k P →
    GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39.IsHeckePrime T0.Q.H T0.Q.l P.asIdeal (charAt P) ∧ charAt P ≠ D.ntw.l i := by sorry
