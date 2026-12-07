-- Prove2me | Theorems.hex_b2.hex_c9.Thm_CrystallineSemistableComparison_Pb_SubquotientResolution_bij
-- name    : CrystallineSemistableComparison.Pb.SubquotientResolution.bij
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:17:59.951755+00:00
-- url     : https://prove2.me/theorems/b2c9e54e-9656-5304-9492-aad01f3f6a1e
-- title:
--   Subquotient Resolution: bij
-- statement:
--   The Subquotient Resolution construction uses the bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/BijCov.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/BijCov.lean#L49-L55

import Mathlib
import Definitions.hex_e1.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_InUQT
import Definitions.hex_e0.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_BijOfSub
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_a8.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittSiteRestrictBijectiveStatement
import Definitions.hex_6a.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittSiteQuotientRestrictBijectiveStatement
import Definitions.hex_ab.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelMorphismCoverCompatStatement
import Definitions.hex_ea.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittCoordQuotientPullBijectiveStatement
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_d3.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_BijCov
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.SubquotientResolution
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG CrystallineSemistableComparison.Pb.LsQ
set_option maxHeartbeats 1000000

theorem CrystallineSemistableComparison.Pb.SubquotientResolution.bij : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (M : Model l K), M.Sm →
    ∀ (n : ℕ) (hn : n ≠ 0) (j : ℕ), Function.Bijective (((mq (F := B.schFn M.p) (ρ := r.ρ) hn).o
      (IdF.span _ ((l : WittVector l r.k) ^ n)) (fun _ => le_rfl)).pull j) := by sorry
