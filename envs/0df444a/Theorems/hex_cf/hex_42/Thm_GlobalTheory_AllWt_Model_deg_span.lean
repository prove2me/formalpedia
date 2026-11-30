-- Prove2me | Theorems.hex_cf.hex_42.Thm_GlobalTheory_AllWt_Model_deg_span
-- name    : GlobalTheory.AllWt.Model.deg_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:15:49.303137+00:00
-- url     : https://prove2.me/theorems/cf422633-18f1-5b26-b4d1-3a4fbc8640b4
-- title:
--   Model: deg span
-- statement:
--   The Model construction uses the deg span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CanonicalExponents.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CanonicalExponents.lean#L15-L34

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CanonicalExponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AllWt GlobalTheory.AllWt.Model
open NumberField IsDedekindDomain MeasureTheory Module
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [StarRing K]

theorem GlobalTheory.AllWt.Model.deg_span {ι : Type} [Fintype ι] [DecidableEq ι] {b : Basis ι K V} {X : InfinitePlace K → Matrix ι ι ℂ}
    {N : (K →+* ℂ) → V → ℝ} (h : IsGram b X N) {j : ℕ} (hj : 0 < j) (e : Fin j → V) (he : LinearIndependent K e) :
    deg N (Submodule.span (𝓞 K) (Set.range e)) =
      -(1 / (2 * (Formalism.HN.nPl K : ℝ))) * Real.log (∏ v, (Formalism.HN.gramPl b X v e).det.re) := by sorry
