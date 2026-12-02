-- Prove2me | Theorems.hex_8c.hex_c8.Thm_RootFieldNumerics_PC_coeff_an
-- name    : RootFieldNumerics.PC.coeff_an
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:47.081368+00:00
-- url     : https://prove2.me/theorems/8cc83467-0483-5b32-a44b-90a1e7116dd9
-- title:
--   PC: coeff an
-- statement:
--   The PC construction uses the coeff an property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PerCoord.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PerCoord.lean#L14-L25

import Definitions.hex_60.hex_88.Def_Development_WeilBound_CoreStatements_FlagImmersions_IpZeroRight
import Definitions.hex_09.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicCoefficientsInFrameStatement
import Definitions.hex_2b.hex_58.Def_Development_WeilBound_CoreStatements_FlagImmersions_PerCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
noncomputable section
open RootFieldNumerics
open PC
open RootFieldNumerics.PC

theorem RootFieldNumerics.PC.coeff_an {n m g : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V) (x : Fin m → (Fin n → ℂ) → Fin g → ℂ)
    (y : (Fin n → ℂ) → Fin g → ℂ) (hx : ∀ i, AnalyticOnNhd ℂ (x i) V) (hy : DifferentiableOn ℂ y V)
    (hli : ∀ t ∈ V, LinearIndependent ℂ fun i => x i t) (hm : ∀ t ∈ V, y t ∈ Submodule.span ℂ (Set.range fun i => x i t)) :
    ∃ w : (Fin n → ℂ) → Fin m → ℂ, (∀ i, AnalyticOnNhd ℂ (fun t => w t i) V) ∧ ∀ t ∈ V, y t = ∑ i, w t i • x i t := by sorry
