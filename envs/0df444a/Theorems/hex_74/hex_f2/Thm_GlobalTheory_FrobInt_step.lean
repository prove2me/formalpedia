-- Prove2me | Theorems.hex_74.hex_f2.Thm_GlobalTheory_FrobInt_step
-- name    : GlobalTheory.FrobInt.step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:25:32.077391+00:00
-- url     : https://prove2.me/theorems/74f2890c-ce80-4459-8e53-859f5b6ceef6
-- title:
--   Frob Int: step
-- statement:
--   The Frob Int construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIntegralityWittTiltAinf.lean#L144-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIntegralityWittTiltAinf.lean#L144-L219

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
variable {l : ℕ} [hl : Fact l.Prime] {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {p q : Type} [Fintype p] [Fintype q]
variable [CharP R l] [CharP K l] [PerfectRing R l] [PerfectRing K l]

theorem GlobalTheory.FrobInt.step (S : Matrix p p (WittVector l R)) (S' : Matrix q q (WittVector l R))
    (Z : Matrix p q (WittVector l K)) (Y : Matrix p q (WittVector l R))
    (h : Z.map (WittVector.map (frobenius K l)) =
      S.map (WittVector.map (algebraMap R K)) * Z * S'.map (WittVector.map (algebraMap R K)) +
        Y.map (WittVector.map (algebraMap R K))) :
    ∃ (Z₀ : Matrix p q (WittVector l R)) (Z' : Matrix p q (WittVector l K))
      (Y' : Matrix p q (WittVector l R)),
      Z = Z₀.map (WittVector.map (algebraMap R K)) + (l : WittVector l K) • Z' ∧
      Z'.map (WittVector.map (frobenius K l)) =
      S.map (WittVector.map (algebraMap R K)) * Z' * S'.map (WittVector.map (algebraMap R K)) +
        Y'.map (WittVector.map (algebraMap R K)) := by sorry
