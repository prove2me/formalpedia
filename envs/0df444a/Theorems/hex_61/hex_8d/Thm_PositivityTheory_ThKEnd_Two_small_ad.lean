-- Prove2me | Theorems.hex_61.hex_8d.Thm_PositivityTheory_ThKEnd_Two_small_ad
-- name    : PositivityTheory.ThKEnd.Two.small_ad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:40:48.782605+00:00
-- url     : https://prove2.me/theorems/618dc318-eba4-5970-855b-ab4a793af37e
-- title:
--   Two: small ad
-- statement:
--   The Two construction uses the small ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L85-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L85-L110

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

theorem PositivityTheory.ThKEnd.Two.small_ad (U : Set (FiniteAdeleRing (𝓞 K) K)) (hU : U ∈ 𝓝 0) : ∃ L : AddSubgroup (FiniteAdeleRing (𝓞 K) K),
    IsOpen (L : Set (FiniteAdeleRing (𝓞 K) K)) ∧ IsCompact (L : Set (FiniteAdeleRing (𝓞 K) K)) ∧
      (L : Set (FiniteAdeleRing (𝓞 K) K)) ⊆ U ∧ ∃ D : ℝ, ∀ x : AdeleRing (𝓞 K) K, ∃ ξ : K,
        ‖pI K (algebraMap K _ ξ + x)‖ ≤ D ∧ pF K (algebraMap K _ ξ + x) ∈ L := by sorry
