-- Prove2me | Theorems.hex_c6.hex_de.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_blkAt__425a6abfda46
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_blkAt__425a6abfda46
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:08:01.930349+00:00
-- url     : https://prove2.me/theorems/c6de3842-8813-4c9e-a2e3-7e08f0a7e0dd
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue continuous blk At  425a6abfda46: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue continuous blk At  425a6abfda46
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue continuous blk At  425a6abfda46 construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue continuous blk At  425a6abfda46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L139-L149

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.RgUd.Form.ColumnElementGluing.Glue

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_blkAt__425a6abfda46 (n N : ℕ) (h : n ≤ N) : Continuous (blkAt k n N h) := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«continuous_blkAt'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_blkAt__425a6abfda46
