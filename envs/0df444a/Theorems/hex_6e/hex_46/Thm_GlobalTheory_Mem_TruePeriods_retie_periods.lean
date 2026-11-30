-- Prove2me | Theorems.hex_6e.hex_46.Thm_GlobalTheory_Mem_TruePeriods_retie_periods
-- name    : GlobalTheory.Mem.TruePeriods.retie_periods
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:13:11.588066+00:00
-- url     : https://prove2.me/theorems/6e46ba03-8725-5719-adab-6c0a9723cdce
-- title:
--   True Periods: retie periods
-- statement:
--   The True Periods construction uses the retie periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeanSquareEvenThetaTwelfthRootInvariant.lean#L301-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeanSquareEvenThetaTwelfthRootInvariant.lean#L301-L316

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TruePeriods
variable {D : D7} {δ : ℂ} {M : IntermediateField ℚ ℂ}

theorem GlobalTheory.Mem.TruePeriods.retie_periods : ∀ D : D7, FieldOK D.host D.what₂.embLL D.embE →
    (∃ δ, IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ) ∧ ∀ δ, IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ →
      (∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M), (∀ x, D.what₂.embLL x ∈ M) ∧
        DataIn D (tor0 D D.host.ccK δ) M) ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (hL : ∀ x, D.what₂.embLL x ∈ M),
        DataIn D (tor0 D D.host.ccK δ) M →
        ∃ c : D.what₂.Tau → D.what₂.LL, (∀ τ, Submodule.span (𝓞 M) {into D M hL (c τ)} = ellT D M τ) ∧
          ∀ ρ : M →ₐ[ℚ] ℂ,
            (∀ τ, (retie D).gx.Om τ ((ρ : M →+* ℂ).comp (into D M hL)) =
              Real.exp (-logMet M (lamOf D D.host.ccK δ) ρ (into D M hL (c τ)))) ∧
            ∀ t, GL3Theta.IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D D.host.ccK δ)) t →
              (retie D).gx.thOne ((ρ : M →+* ℂ).comp (into D M hL)) ^ 2 =
                GL3Theta.normSq1 (lamConj M ρ (lamOf D D.host.ccK δ))
                  (GL3Theta.th0 (lamConj M ρ (lamOf D D.host.ccK δ)) t) := by sorry
