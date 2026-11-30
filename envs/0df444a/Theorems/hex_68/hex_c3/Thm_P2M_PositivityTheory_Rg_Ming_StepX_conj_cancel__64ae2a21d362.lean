-- Prove2me | Theorems.hex_68.hex_c3.Thm_P2M_PositivityTheory_Rg_Ming_StepX_conj_cancel__64ae2a21d362
-- name    : P2M_PositivityTheory_Rg_Ming_StepX_conj_cancel__64ae2a21d362
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:59:21.037966+00:00
-- url     : https://prove2.me/theorems/68c338a7-dfa9-5ba3-9cbb-ca3d3577929e
-- title:
--   P2 M Positivity Theory Rg Ming Step X conj cancel  64ae2a21d362: P2 M Positivity Theory Rg Ming Step X conj cancel  64ae2a21d362
-- statement:
--   The P2 M Positivity Theory Rg Ming Step X conj cancel  64ae2a21d362 construction uses the P2 M Positivity Theory Rg Ming Step X conj cancel  64ae2a21d362 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MemBallMSelf.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MemBallMSelf.lean#L22-L24

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_13.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MemBallMSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.StepX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}

theorem P2M_PositivityTheory_Rg_Ming_StepX_conj_cancel__64ae2a21d362 (h : GL (Fin n) k) (g : GL (Fin r) k) (x : Matrix (Fin n) (Fin r) k) :
    h.val * ((h⁻¹ : GL (Fin n) k).val * x * (g⁻¹ : GL (Fin r) k).val) * g.val = x := by sorry

alias «PositivityTheory».«Rg».«Ming».«StepX».«conj_cancel'» := P2M_PositivityTheory_Rg_Ming_StepX_conj_cancel__64ae2a21d362
