-- Prove2me | Theorems.hex_c3.hex_21.Thm_PositivityTheory_KRealA_scalarEnd_of
-- name    : PositivityTheory.KRealA.scalarEnd_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:03:45.737791+00:00
-- url     : https://prove2.me/theorems/c321b9bd-61c5-512e-b6ae-e9e3b2eb86f8
-- title:
--   KReal A: scalar End of
-- statement:
--   The KReal A construction uses the scalar End of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/KRealAsmOne.lean#L78-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/KRealAsmOne.lean#L78-L99

import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_ed.hex_99.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_Tensor
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockQuot ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.KRealA

theorem PositivityTheory.KRealA.scalarEnd_of {R S : ℕ} (M : GKMod R S) (hi : Formalism.MainNotions.SchurIrreducible.IrrGK M) (hr : Module.rank ℂ M.V ≤ Cardinal.aleph0) :
    ScalarEnd M := by sorry
