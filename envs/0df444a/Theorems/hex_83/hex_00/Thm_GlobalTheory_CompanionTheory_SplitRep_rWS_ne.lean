-- Prove2me | Theorems.hex_83.hex_00.Thm_GlobalTheory_CompanionTheory_SplitRep_rWS_ne
-- name    : GlobalTheory.CompanionTheory.SplitRep.rWS_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:13:31.078358+00:00
-- url     : https://prove2.me/theorems/830026f6-9cc1-5a66-9c17-90fb4545b577
-- title:
--   Split Rep: r WS ne
-- statement:
--   The Split Rep construction uses the r WS ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitRepresentationHypothesis.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitRepresentationHypothesis.lean#L44-L49

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair
import Theorems.hex_d2.hex_25.Thm_GlobalTheory_CompanionTheory_WeilSplit_nsg_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitRep
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair nsg_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitRep.rWS_ne (χ : AddChar F Circle) {g : Matrix (Fin 2) (Fin 2) F} (h : g 1 0 ≠ 0)
    (Φ : F × F → ℂ) (z : F × F) :
    rWS χ g Φ z = (((modulus (g 1 0) : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ u, (χ ((g 0 0 * (z.1 * z.2) + g 1 1 * (u.1 * u.2) - (u.1 * z.2 + u.2 * z.1)) / g 1 0) : ℂ) * Φ u
        ∂muS χ := by sorry
