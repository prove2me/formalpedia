-- Prove2me | Theorems.hex_d3.hex_d2.Thm_PositivityTheory_SiegelWeilFormula_KLI_evX_mulR
-- name    : PositivityTheory.SiegelWeilFormula.KLI.evX_mulR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:06:08.699734+00:00
-- url     : https://prove2.me/theorems/d3d2eab6-7916-5be5-86b6-b0db37397049
-- title:
--   KLI: ev X mul R
-- statement:
--   The KLI construction uses the ev X mul R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/UnitDetOfUnitary.lean#L57-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/UnitDetOfUnitary.lean#L57-L76

import Definitions.hex_f0.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IntegrandMono
import Definitions.hex_fc.hex_bc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_MobJJDiag
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
import Definitions.hex_d8.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_UnitDetOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
open Complex MvPolynomial

theorem PositivityTheory.SiegelWeilFormula.KLI.evX_mulR (Q : PX m n) (a : Matrix (Fin n) (Fin n) ℂ) :
    ∃ Q' : PX m n, Q'.totalDegree ≤ Q.totalDegree ∧ ∀ u : Fin m → Fin n → ℂ, evX Q (Matrix.of u * a) = evX Q' u := by sorry
