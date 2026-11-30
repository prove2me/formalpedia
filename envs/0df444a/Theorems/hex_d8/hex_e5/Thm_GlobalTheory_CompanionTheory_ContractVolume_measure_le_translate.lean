-- Prove2me | Theorems.hex_d8.hex_e5.Thm_GlobalTheory_CompanionTheory_ContractVolume_measure_le_translate
-- name    : GlobalTheory.CompanionTheory.ContractVolume.measure_le_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:35.139948+00:00
-- url     : https://prove2.me/theorems/d8e592bc-599e-57c5-b911-bc6123733e6a
-- title:
--   Contract Volume: measure le translate
-- statement:
--   The Contract Volume construction uses the measure le translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetVolumeBound.lean#L228-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetVolumeBound.lean#L228-L244

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_b4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImageDoubleCoset
import Definitions.hex_07.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImagePrincipalPosLtTop
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotone
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cb.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContractVolume
open ValuativeRel Matrix MeasureTheory GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ContractVolume.measure_le_translate {N : ℕ} [MeasurableSpace (AdGL k N)] [BorelSpace (AdGL k N)]
    (μ : Measure (AdGL k N)) [μ.IsMulLeftInvariant] (K : Subgroup (GL (Fin N) k))
    (s w : GL (Fin N) k) (hc : Commute s w) (hw : ∀ x ∈ K, w * x * w⁻¹ ∈ K) :
    μ ((QuotientGroup.mk : GL (Fin N) k → AdGL k N) '' {g | ∃ x ∈ K, ∃ y ∈ K, g = x * s * y}) ≤
      μ ((QuotientGroup.mk : GL (Fin N) k → AdGL k N) ''
        {g | ∃ x ∈ K, ∃ y ∈ K, g = x * (s * w) * y}) := by sorry
