-- Prove2me | Theorems.hex_a4.hex_d8.Thm_PositivityTheory_ThKEnd_Two_siegel_ad
-- name    : PositivityTheory.ThKEnd.Two.siegel_ad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:34.383504+00:00
-- url     : https://prove2.me/theorems/a4d8b63a-e4f7-5093-ac8a-9dfafd4249b4
-- title:
--   Two: siegel ad
-- statement:
--   The Two construction uses the siegel ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L117-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L117-L183

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}

theorem PositivityTheory.ThKEnd.Two.siegel_ad {u : (AdeleRing (𝓞 K) K)ˣ} (hu : 2 * pI K (u⁻¹).1 = 1) (hu' : pF K (u⁻¹).1 = 1) :
    ∃ Ω : Set SL(2, AdeleRing (𝓞 K) K), IsCompact Ω ∧ ∀ g, ∃ γ ∈ (Matrix.SpecialLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K))).range,
      ∃ k : ℕ, ∃ κ ∈ Ω, γ * g = dia u ^ k * κ := by sorry
