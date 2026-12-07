-- Prove2me | Theorems.hex_d2.hex_eb.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_Dirichlet_boxF_mem_nhds
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.Dirichlet.boxF_mem_nhds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:28:45.369631+00:00
-- url     : https://prove2.me/theorems/d2eb5b64-fd96-54c8-b2da-cfa3b81ea151
-- title:
--   Dirichlet: box F mem nhds
-- statement:
--   The Dirichlet construction uses the box F mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicTensorRationalApproximation.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicTensorRationalApproximation.lean#L53-L65

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_36.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicTensorRationalApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple GlobalTheory.CompanionTheory.RedCov.Simple.Dirichlet
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RedCov.Simple.Dirichlet.boxF_mem_nhds {ε : ℝ} (hε : 0 < ε) : boxF F ε ∈ nhds (0 : AF F) := by sorry
