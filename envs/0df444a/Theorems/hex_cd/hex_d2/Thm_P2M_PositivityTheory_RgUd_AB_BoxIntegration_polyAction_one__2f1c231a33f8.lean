-- Prove2me | Theorems.hex_cd.hex_d2.Thm_P2M_PositivityTheory_RgUd_AB_BoxIntegration_polyAction_one__2f1c231a33f8
-- name    : P2M_PositivityTheory_RgUd_AB_BoxIntegration_polyAction_one__2f1c231a33f8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:02:33.479159+00:00
-- url     : https://prove2.me/theorems/cdd29e7c-c8f9-5698-bdfb-5617b1a29379
-- title:
--   P2 M Positivity Theory Rg Ud AB Box Integration poly Action one  2f1c231a33f8: P2 M Positivity Theory Rg Ud AB Box Integration poly Action one  2f1c231a33f8
-- statement:
--   The P2 M Positivity Theory Rg Ud AB Box Integration poly Action one  2f1c231a33f8 construction uses the P2 M Positivity Theory Rg Ud AB Box Integration poly Action one  2f1c231a33f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/FiniteImageOfEventually.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TraceDistributionsGL/FiniteImageOfEventually.lean#L33-L34

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Definitions.hex_7c.hex_12.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetUpdateRowOneLast
import Definitions.hex_30.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FiniteImageOfEventually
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

theorem P2M_PositivityTheory_RgUd_AB_BoxIntegration_polyAction_one__2f1c231a33f8 (p : Mx k n × Vc k n) : actP (1 : GL (Fin (n + 1)) k) p = p := by sorry

alias «PositivityTheory».«RgUd».«AB».«BoxIntegration».«polyAction_one₂» := P2M_PositivityTheory_RgUd_AB_BoxIntegration_polyAction_one__2f1c231a33f8
