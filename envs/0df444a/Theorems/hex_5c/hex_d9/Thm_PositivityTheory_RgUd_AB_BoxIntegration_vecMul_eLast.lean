-- Prove2me | Theorems.hex_5c.hex_d9.Thm_PositivityTheory_RgUd_AB_BoxIntegration_vecMul_eLast
-- name    : PositivityTheory.RgUd.AB.BoxIntegration.vecMul_eLast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:22:08.55914+00:00
-- url     : https://prove2.me/theorems/5cd98bfe-be70-426d-b3bc-910c38d37412
-- title:
--   Box Integration: vec Mul e Last
-- statement:
--   The Box Integration construction uses the vec Mul e Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/FiniteImageOfEventually.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/FiniteImageOfEventually.lean#L78-L80

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Definitions.hex_7c.hex_12.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetUpdateRowOneLast
import Definitions.hex_30.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FiniteImageOfEventually
import Theorems.hex_ad.hex_bd.Thm_GlobalTheory_BZMir_vecMul_eLast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.FourierPi GlobalTheory.BZMir
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.BoxIntegration
open PositivityTheory.RgUd.AB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ}

theorem PositivityTheory.RgUd.AB.BoxIntegration.vecMul_eLast (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : vecMul (eLast k n) M = fun j => M (Fin.last n) j := by sorry
