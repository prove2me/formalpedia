-- Prove2me | Theorems.hex_cc.hex_bb.Thm_GlobalTheory_CompanionTheory_ChartLocBc_mem_some
-- name    : GlobalTheory.CompanionTheory.ChartLocBc.mem_some
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:40:41.885878+00:00
-- url     : https://prove2.me/theorems/ccbb5cfc-17e1-594b-9586-a7c957d909bf
-- title:
--   Chart Loc Bc: mem some
-- statement:
--   The Chart Loc Bc construction uses the mem some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StdSomeZero.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StdSomeZero.lean#L114-L117

import Mathlib
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_39.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBcOfNe
import Definitions.hex_f3.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmorFrFrame
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartLocBc
variable {b : Base} {L : b.Fun}

theorem GlobalTheory.CompanionTheory.ChartLocBc.mem_some (Q : ObjectProperty (Thick L)) (c : b.R) {r : ℤ} (hr : r ≤ 0) (T : Q.FullSubcategory)
    (x : (sP Q).A.obj T) : x ∈ (stdI Q (some r) c).S T := by sorry
