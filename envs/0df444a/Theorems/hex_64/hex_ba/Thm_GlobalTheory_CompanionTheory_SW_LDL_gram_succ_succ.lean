-- Prove2me | Theorems.hex_64.hex_ba.Thm_GlobalTheory_CompanionTheory_SW_LDL_gram_succ_succ
-- name    : GlobalTheory.CompanionTheory.SW.LDL.gram_succ_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T12:06:40.627033+00:00
-- url     : https://prove2.me/theorems/64ba4ca8-d2b8-4f7f-b7b3-f77aa1da38c2
-- title:
--   LDL: gram succ succ
-- statement:
--   The LDL construction uses the gram succ succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianOpenChartDiagonalUnipotent.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianOpenChartDiagonalUnipotent.lean#L90-L93

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b4.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorInvolutionAlgebraPropertiesStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_00.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOpenChartDiagonalUnipotent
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.LDL
variable {R K : Type} [CommRing R] [CommRing K]
variable (ι : R →+* K) (τ : K →+* K)

theorem GlobalTheory.CompanionTheory.SW.LDL.gram_succ_succ {n : ℕ} (d : Fin (n + 1) → Rˣ) (u : Up (n + 1) → K) (i j : Fin n) :
    gram ι τ d u i.succ j.succ =
      gram ι τ (Fin.tail d) (tailU u) i j + τ (headU u i) * ι (d 0) * headU u j := by sorry
