-- Prove2me | Theorems.hex_80.hex_b9.Thm_GlobalTheory_FrobDense_dense_frob
-- name    : GlobalTheory.FrobDense.dense_frob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:41:20.314652+00:00
-- url     : https://prove2.me/theorems/80b9a6ed-776d-5bef-98da-ab76289e7ad2
-- title:
--   Frob Dense: dense frob
-- statement:
--   The Frob Dense construction uses the dense frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DenseFrobeniusSplitPlaces.lean#L75-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DenseFrobeniusSplitPlaces.lean#L75-L95

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual
open GlobalTheory GlobalTheory.FrobDense

theorem GlobalTheory.FrobDense.dense_frob (hC : GlobalTheory.TwSys.Cheb) {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
    (i : N.Loc) : Dense {σ : GE N | ∃ w, SplitOut N i w ∧ ∃ B : ValuationSubring N.Om,
      Formalism.ConjugateSelfDual.IsPlaceOver (F := H.E) B w ∧ Formalism.ConjugateSelfDual.IsFrob (F := H.E) B (Formalism.ConjugateSelfDual.normV w) σ} := by sorry
