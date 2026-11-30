-- Prove2me | Theorems.hex_74.hex_fc.Thm_GlobalTheory_TwSys_ResidualCompare_loose_of_residualBoundOn
-- name    : GlobalTheory.TwSys.ResidualCompare.loose_of_residualBoundOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:42.484126+00:00
-- url     : https://prove2.me/theorems/74fcd77e-0759-58a2-8ffa-12b3d24bd5d3
-- title:
--   Residual Compare: loose of residual Bound On
-- statement:
--   The Residual Compare construction uses the loose of residual Bound On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L133-L137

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

theorem GlobalTheory.TwSys.ResidualCompare.loose_of_residualBoundOn {i : X.Tw} {T : Set (X.Sig i)} (h : ResidualBoundOn bkP i T) (hl : nu X i = 0)
    (hT : ∀ s ∈ T, GalHyp bkP i s) : ∃ R n M₀ : ℕ, ∀ M, M₀ ≤ M → AtLevel₁ bkP i T R n M := by sorry
