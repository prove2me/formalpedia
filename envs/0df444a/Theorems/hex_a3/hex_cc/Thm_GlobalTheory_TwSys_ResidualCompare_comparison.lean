-- Prove2me | Theorems.hex_a3.hex_cc.Thm_GlobalTheory_TwSys_ResidualCompare_comparison
-- name    : GlobalTheory.TwSys.ResidualCompare.comparison
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:13:58.4202+00:00
-- url     : https://prove2.me/theorems/a3ccfcc8-5d02-59b0-b822-c52a513ddbf8
-- title:
--   Residual Compare: comparison
-- statement:
--   The Residual Compare construction uses the comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L159-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L159-L167

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)

theorem GlobalTheory.TwSys.ResidualCompare.comparison :
    (∀ (i : X.Tw) (T : Set (X.Sig i)) (R n M : ℕ), 1 ≤ M → (AtLevel₁ bkP i T R n M ↔ AtLevel₂ bkP i T R n M)) ∧
    (ResidualBoundOddPrimes bkP ↔ ∀ (i : X.Tw) (T : Set (X.Sig i)), nu X i = 0 → (∀ s ∈ T, GalHyp bkP i s) →
      ∃ R n M₀ : ℕ, ∀ M, M₀ ≤ M → AtLevel₂ bkP i T R n M) ∧
    (∀ (i : X.Tw) (T : Set (X.Sig i)), ResidualBoundOn bkP i T ↔ (nu X i = 0 → (∀ s ∈ T, GalHyp bkP i s) →
      ∃ R : ℕ, ∀ M : ℕ, 4 * D.R.r * R + 1 < X.l i ^ M → AtLevel₁ bkP i T R (4 * D.R.r * R) M)) ∧
    ((∀ (i : X.Tw) (T : Set (X.Sig i)), ResidualBoundOn bkP i T) → ResidualBoundOddPrimes bkP) := by sorry
