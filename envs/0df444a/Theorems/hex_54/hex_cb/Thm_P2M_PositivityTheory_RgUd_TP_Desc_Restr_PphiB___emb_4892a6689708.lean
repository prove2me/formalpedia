-- Prove2me | Theorems.hex_54.hex_cb.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___emb_4892a6689708
-- name    : P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___emb_4892a6689708
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:33.992574+00:00
-- url     : https://prove2.me/theorems/54cba75d-a64c-5f93-882b-642a045219dd
-- title:
--   P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   emb 4892a6689708: P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   emb 4892a6689708
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   emb 4892a6689708 construction uses the P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   emb 4892a6689708 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/ContinuousEF.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/ContinuousEF.lean#L137-L138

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

theorem P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___emb_4892a6689708 : Topology.IsClosedEmbedding (φ B (n := n)) := by sorry

alias «PositivityTheory».«RgUd».«TP».«Desc».«Restr».«PphiB».«φ_emb» := P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___emb_4892a6689708
