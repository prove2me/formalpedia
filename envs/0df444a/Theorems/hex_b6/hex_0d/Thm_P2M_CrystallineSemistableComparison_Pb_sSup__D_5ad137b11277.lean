-- Prove2me | Theorems.hex_b6.hex_0d.Thm_P2M_CrystallineSemistableComparison_Pb_sSup__D_5ad137b11277
-- name    : P2M_CrystallineSemistableComparison_Pb_sSup__D_5ad137b11277
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:45:27.120721+00:00
-- url     : https://prove2.me/theorems/b60d9168-ae51-55a6-9ef9-68010791cdbb
-- title:
--   P2 M Crystalline Semistable Comparison Pb s Sup  D 5ad137b11277: P2 M Crystalline Semistable Comparison Pb s Sup  D 5ad137b11277
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb s Sup  D 5ad137b11277 construction uses the P2 M Crystalline Semistable Comparison Pb s Sup  D 5ad137b11277 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/RSubOneMem.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/RSubOneMem.lean#L66-L67

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_cf.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicativeStatement
import Definitions.hex_4b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdealStatement
import Definitions.hex_8a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosedStatement
import Definitions.hex_ea.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependentStatement
import Definitions.hex_4f.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLiftStatement
import Definitions.hex_d3.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupremumTwistingOpensEqTopStatement
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem P2M_CrystallineSemistableComparison_Pb_sSup__D_5ad137b11277 {R : Type} [CommRing R] {X : Scheme.{0}} (D : E.LineData X) (N : ℕ)
    (i : X ⟶ ReciprocityTheory.ChartRestriction.G.Geo.Tor.PSpace R N) (h : IsTautologicalLineAt D N i) : sSup (𝒱D D) = ⊤ := by sorry

alias «CrystallineSemistableComparison».«Pb».«sSup_𝒱D» := P2M_CrystallineSemistableComparison_Pb_sSup__D_5ad137b11277
