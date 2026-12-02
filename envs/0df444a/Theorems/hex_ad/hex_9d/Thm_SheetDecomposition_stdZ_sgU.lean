-- Prove2me | Theorems.hex_ad.hex_9d.Thm_SheetDecomposition_stdZ_sgU
-- name    : SheetDecomposition.stdZ_sgU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:23:16.797353+00:00
-- url     : https://prove2.me/theorems/ad9de6cf-fde9-596a-83c9-44e7309e397f
-- title:
--   Sheet Decomposition: std Z sg U
-- statement:
--   The Sheet Decomposition construction uses the std Z sg U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolStdZ.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolStdZ.lean#L39-L48

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_75.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameInversePropertiesStatement
import Definitions.hex_93.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAdaptedFrameBisStatement
import Definitions.hex_6a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameDeterminesLatticeStatement
import Definitions.hex_9c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameOfEquivalentStatement
import Definitions.hex_c1.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameChangeUnitaryStatement
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTranslatedRiemannLatticeStatement
import Definitions.hex_65.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicAdaptedFrameOnBallStatement
import Definitions.hex_cc.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusMulStatement
import Definitions.hex_fd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusZeroEqIffUnitaryStatement
import Definitions.hex_28.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusTransitiveStatement
import Definitions.hex_46.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChangeStatement
import Definitions.hex_a6.hex_8f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolStdZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ] {F : UnivFam E Ψ j j' n g Λ} (C : LatEmb F)

theorem SheetDecomposition.stdZ_sgU (τ : Ψ) {A A' : Matrix (Fin (j + j')) (Sg j j') ℂ} (hA : Aᴴ * C.sgr τ * A = sgI j j')
    (hA' : A'ᴴ * C.sgr τ * A' = sgI j j') : IsSgU (C.cinv A τ * A') := by sorry
