-- Prove2me | Theorems.hex_75.hex_a5.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_Split_pi_split
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split.pi_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:19:01.5754+00:00
-- url     : https://prove2.me/theorems/75a5df1b-2bb7-5aff-9ba1-d6ce2b33bd3d
-- title:
--   Split: pi split
-- statement:
--   The Split construction uses the pi split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianBlockDecompositionHomeomorph.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianBlockDecompositionHomeomorph.lean#L42-L52

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_ad.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorelStatement
import Definitions.hex_da.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDecompositionHomeomorph
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStage GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split.pi_split {ι κ τ B : Type} [Fintype ι] [Fintype κ] [Fintype τ] [MeasurableSpace B]
    (φ : κ ⊕ τ ≃ ι) (ν : Measure B) [SigmaFinite ν] :
    MeasurePreserving (fun x : ι → B => ((fun j => x (φ (Sum.inl j)), fun p => x (φ (Sum.inr p))) :
        (κ → B) × (τ → B)))
      (Measure.pi fun _ : ι => ν)
      ((Measure.pi fun _ : κ => ν).prod (Measure.pi fun _ : τ => ν)) := by sorry
