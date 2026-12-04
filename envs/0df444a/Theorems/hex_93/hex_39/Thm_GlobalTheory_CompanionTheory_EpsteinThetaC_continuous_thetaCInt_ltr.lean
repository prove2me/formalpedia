-- Prove2me | Theorems.hex_93.hex_39.Thm_GlobalTheory_CompanionTheory_EpsteinThetaC_continuous_thetaCInt_ltr
-- name    : GlobalTheory.CompanionTheory.EpsteinThetaC.continuous_thetaCInt_ltr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:53:35.792967+00:00
-- url     : https://prove2.me/theorems/93391c3b-891f-5fab-bf75-82d938fb18c8
-- title:
--   Epstein Theta C: continuous theta CInt ltr
-- statement:
--   The Epstein Theta C construction uses the continuous theta CInt ltr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousTranslatedIntegrand.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousTranslatedIntegrand.lean#L64-L72

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_fe.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralOfContinuousUncurry
import Definitions.hex_48.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTranslatedIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinThetaC
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpsteinThetaC.continuous_thetaCInt_ltr {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]
    [DecidableEq ι] (w : InfinitePlace k) {Ψ : (ι → 𝔸[k]) → ℂ}
    (hΨ : Ψ ∈ schwartzBruhatPi k ι) (ω : HeckeCharacter k) :
    Continuous fun p : {r : ℝ // 0 < r} × GL ι 𝔸[k] ↦ thetaCInt w (ltr p.2 Ψ) ω p.1 := by sorry
