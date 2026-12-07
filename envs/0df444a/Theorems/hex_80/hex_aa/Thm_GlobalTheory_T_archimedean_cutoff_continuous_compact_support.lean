-- Prove2me | Theorems.hex_80.hex_aa.Thm_GlobalTheory_T_archimedean_cutoff_continuous_compact_support
-- name    : GlobalTheory.T.archimedean_cutoff_continuous_compact_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:17:33.887944+00:00
-- url     : https://prove2.me/theorems/80aaf3c1-3302-553d-90a9-d2cdf4134f46
-- title:
--   T: archimedean cutoff continuous compact support
-- statement:
--   The T construction uses the archimedean cutoff continuous compact support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanCutoffContinuousCompactSupportStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanCutoffContinuousCompactSupportStatement.lean#L9-L11

import Mathlib
import Definitions.hex_e3.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCutoffContinuousCompactSupport
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_e0.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormulaStatement
import Definitions.hex_4c.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSetStatement
import Definitions.hex_19.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCutoffContinuousCompactSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.archimedean_cutoff_continuous_compact_support : ∀ (F : Type) [Field F] [NumberField F] (G : Ainf F → ℝ) (a : (AF F)ˣ), Continuous G → HasCompactSupport G →
    Continuous (phiA G a) ∧ HasCompactSupport (phiA G a) := by sorry
