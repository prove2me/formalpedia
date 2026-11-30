-- Prove2me | Theorems.hex_aa.hex_12.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___apply_mulVec_c8ac0f38cf56
-- name    : P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___apply_mulVec_c8ac0f38cf56
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:59:44.753571+00:00
-- url     : https://prove2.me/theorems/aa123666-11b8-5671-8835-1bfc6713d388
-- title:
--   P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   apply mul Vec c8ac0f38cf56: P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   apply mul Vec c8ac0f38cf56
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   apply mul Vec c8ac0f38cf56 construction uses the P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   apply mul Vec c8ac0f38cf56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/ContinuousEF.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/ContinuousEF.lean#L77-L78

import Definitions.hex_c2.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FbExists
import Definitions.hex_4a.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_ContinuousEF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiB
open PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___apply_mulVec_c8ac0f38cf56 (x : Matrix (Fin n) (Fin n) k) (v : Fin n → k) : φ B x *ᵥ eF B v = eF B (x *ᵥ v) := by sorry

alias «PositivityTheory».«RgUd».«TP».«Desc».«Restr».«PphiB».«φ_apply_mulVec» := P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___apply_mulVec_c8ac0f38cf56
