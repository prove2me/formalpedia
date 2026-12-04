-- Prove2me | Theorems.hex_a8.hex_de.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_hv
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.continuous_hv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:59:22.010939+00:00
-- url     : https://prove2.me/theorems/a8de5d7a-e37d-56d2-93d8-11a72e2ad925
-- title:
--   Struct: continuous hv
-- statement:
--   The Struct construction uses the continuous hv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabiliserSplittingAdelic.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabiliserSplittingAdelic.lean#L24-L29

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabiliserSplittingAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.continuous_hv {A X : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [TopologicalSpace X] {M : ℕ} {s : A →+* A} (hs : Continuous s) (J : Matrix (Fin M) (Fin M) A)
    {w v : X → Fin M → A} (hw : Continuous w) (hv' : Continuous v) :
    Continuous fun x => hv s J (w x) (v x) := by sorry
