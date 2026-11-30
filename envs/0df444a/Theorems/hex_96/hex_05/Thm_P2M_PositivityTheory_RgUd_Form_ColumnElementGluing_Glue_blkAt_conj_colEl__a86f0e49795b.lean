-- Prove2me | Theorems.hex_96.hex_05.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_conj_colEl__a86f0e49795b
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_conj_colEl__a86f0e49795b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:18.386055+00:00
-- url     : https://prove2.me/theorems/96053d28-aa75-5695-84e2-fb24dad8a1d4
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue blk At conj col El  a86f0e49795b: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue blk At conj col El  a86f0e49795b
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue blk At conj col El  a86f0e49795b construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue blk At conj col El  a86f0e49795b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L255-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L255-L260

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

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_conj_colEl__a86f0e49795b {m N : ℕ} (h : m + 2 ≤ N) (g : GL (Fin (m + 1)) k) (x : Fin (m + 1) → k) :
    blkAt k (m + 1) N (by omega) g * colEl k m N h x * (blkAt k (m + 1) N (by omega) g)⁻¹ =
      colEl k m N h ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) *ᵥ x) := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«blkAt_conj_colEl'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_conj_colEl__a86f0e49795b
