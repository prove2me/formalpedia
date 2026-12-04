-- Prove2me | Theorems.hex_71.hex_7d.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_zetaR_nonneg
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.zetaR_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:35:29.450913+00:00
-- url     : https://prove2.me/theorems/717d1e18-166a-5b8b-b594-15479be4449f
-- title:
--   HS: zeta R nonneg
-- statement:
--   The HS construction uses the zeta R nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableDenominatorPowerOfLt.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableDenominatorPowerOfLt.lean#L20-L21

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_7a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermOf
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaEqLatticeIndexStatement
import Definitions.hex_0a.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlockQuotientInjectionStatement
import Definitions.hex_1c.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionSumZetaBoundDeltaStatement
import Definitions.hex_ce.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlockSeriesZetaBoundStatement
import Definitions.hex_34.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableDenominatorPowerOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.zetaR_nonneg (K : Type) [Field K] [NumberField K] (r : ℝ) : 0 ≤ zetaR K r := by sorry
